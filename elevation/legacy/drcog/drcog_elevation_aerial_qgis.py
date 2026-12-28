"""
DRCOG Elevation (DEM + Contours) + Aerial - QGIS Processing tool

Downloads the DRCOG 2020 lidar DEM tiles that cover an area of interest from
DRCOG's lidar archive, mosaics them into one GeoTIFF clipped to the AOI (plus
an optional buffer), and generates a contour shapefile.

Install: Processing Toolbox > Python icon > "Add Script to Toolbox..." and pick
this file. The tool appears under Scripts > DRCOG > "DRCOG Elevation (DEM + Contours) + Aerial".

Uses only what ships with QGIS (GDAL/OGR and the Python standard library).
"""
import concurrent.futures as cf
import csv
import http.client
import os
import re
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

import numpy as np
from osgeo import gdal, ogr, osr
from qgis.core import (QgsCoordinateReferenceSystem, QgsCoordinateTransform,
                       QgsGeometry, QgsProcessing, QgsProcessingAlgorithm,
                       QgsProcessingException, QgsProcessingParameterBoolean,
                       QgsProcessingParameterEnum,
                       QgsProcessingParameterFeatureSource,
                       QgsProcessingParameterFile,
                       QgsProcessingParameterNumber,
                       QgsProcessingParameterFolderDestination,
                       QgsProcessingParameterString,
                       QgsProcessingContext, QgsRectangle,
                       QgsProcessingLayerPostProcessorInterface,
                       QgsRasterBandStats, QgsRasterLayer, QgsSingleBandPseudoColorRenderer)
from qgis.PyQt.QtCore import QCoreApplication
from qgis.PyQt.QtXml import QDomDocument

BUCKET = "https://lidararchive.s3.amazonaws.com"
# (label, dataset prefix or None for auto, EPSG)
DATASETS = [
    ("Auto: QL2 2 ft, Central zone, else North zone", None, None),
    ("2020_CSPC_Q2: QL2 2 ft, CO Central ftUS", "2020_CSPC_Q2", 6428),
    ("2020_CSPN_Q2: QL2 2 ft, CO North ftUS", "2020_CSPN_Q2", 6430),
    ("2020_CSPC_Q1: QL1 1 ft (partial coverage), CO Central ftUS", "2020_CSPC_Q1", 6428),
    ("2020_CSPN_Q1: QL1 1 ft (partial coverage), CO North ftUS", "2020_CSPN_Q1", 6430),
]
EPSG = {d[1]: d[2] for d in DATASETS if d[1]}
TILE_FT = 5280.0
NODATA = -999999.0
DEFAULT_CACHE = os.path.join(os.path.expanduser("~"), ".cache", "drcog_dem")


def _get(url, timeout=120, tries=4):
    for i in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=timeout) as r:
                return r.read()
        except (OSError, http.client.HTTPException):
            if i == tries - 1:
                raise
            time.sleep(2 ** i)


def tile_index(dataset, cache, feedback):
    """[(tile, minx, miny, maxx, maxy)] for a dataset, cached as CSV."""
    path = os.path.join(cache, f"drcog_{dataset}_index.csv")
    if os.path.exists(path):
        with open(path, newline="") as f:
            return [(r[0], *map(float, r[1:])) for r in csv.reader(f)]
    feedback.pushInfo(f"Building {dataset} tile index (one-time, ~15 s)...")
    keys, token = [], None
    while True:
        url = f"{BUCKET}/?list-type=2&prefix={dataset}/&max-keys=1000"
        if token:
            url += "&continuation-token=" + urllib.parse.quote(token)
        root = ET.fromstring(_get(url))
        ns = {"s": root.tag.split("}")[0].strip("{")}
        keys += [k.text for k in root.findall("s:Contents/s:Key", ns)]
        nxt = root.find("s:NextContinuationToken", ns)
        if nxt is None:
            break
        token = nxt.text
    tifs = {k[:-4] for k in keys if k.lower().endswith(".tif")}
    tfws = sorted(k for k in keys if k.lower().endswith(".tfw") and k[:-4] in tifs)

    def world(k):
        a, _, _, e, cx, cy = [float(v) for v in _get(f"{BUCKET}/{k}", 60).split()]
        minx, maxy = cx - a / 2, cy - e / 2  # .tfw gives the top-left pixel centre
        return (os.path.basename(k)[:-4], minx, maxy - TILE_FT, minx + TILE_FT, maxy)

    with cf.ThreadPoolExecutor(24) as ex:
        rows = list(ex.map(world, tfws))
    os.makedirs(cache, exist_ok=True)
    with open(path, "w", newline="") as f:
        csv.writer(f).writerows(rows)
    feedback.pushInfo(f"  {len(rows)} tiles indexed")
    return rows


def download(url, dest):
    if os.path.exists(dest) and os.path.getsize(dest) > 0:
        return dest
    tmp = dest + ".part"
    with urllib.request.urlopen(url, timeout=300) as r, open(tmp, "wb") as f:
        while True:
            chunk = r.read(1 << 20)
            if not chunk:
                break
            f.write(chunk)
    os.replace(tmp, dest)
    return dest


# DRCOG Denver Regional Aerial Photography Project (DRAPP) orthos in
# drapparchive.s3.amazonaws.com/<year>/. 2014 onward share one tile scheme in
# NAD83(2011) Colorado Central ftUS: whole 1-mile tiles (e.g. S1W108, 5280 ft,
# 6 in or 12 in) and 3 in quarter tiles (S1W108a-d: NW, NE, SW, SE, 2640 ft).
# Older years use other schemes and are not offered.
AERIAL_BUCKET = "https://drapparchive.s3.amazonaws.com"
AERIAL_EPSG = 6428
AERIAL_YEARS = ["2024", "2022", "2020", "2018", "2016", "2014"]
AERIAL_YEAR_CHOICES = ["Latest available"] + AERIAL_YEARS
AERIAL_RES = [("Native (3 in where available)", None), ("6 in", 0.5), ("1 ft", 1.0)]
QUARTER = {"a": (0, 0), "b": (2640, 0), "c": (0, 2640), "d": (2640, 2640)}
# top-left corner of every whole tile, from the bucket's .tfw files: name,left,top
AERIAL_GRID = (
    "eNpt3Tt648rablm/2nKMlMSL2IByyylj9b8nJWqL8Y7Jp5xjjLP/BOZSiowEEPj+n4//++Pfv//z"
    "9XH5+Hp8/p+P++X+/fX5f/0/T/548u12f+PPH75+PK5v/PXk++fXG19++PZ5/Xjj65Pv9/dD3n74"
    "/vXv/ZD3J39/vR/y+4e/v27vh3w8+fvxdsiPVH5er3+cynEqx6kcp3KcynEqx6kcp3KcysOfVn7d"
    "P+9/bCVsJWwlbCVsJWwlbCVsJWzl+CuVH4/HH6dynMpxKsepHKdynMpxKsepHKfy8MXKz9v944+t"
    "hK2ErYSthK2ErYSthK2ErRxfU/lzvn+cynEqx6kcp3KcynEqx6kcp3KcysM3Kz9uH3+/rjcrYSth"
    "K2ErYSthK2ErYSthK8f3VP77/vt1vadynMpxKsepHKdynMpxKsepHKfy8LeV/67Xv1/XbythK2Er"
    "YSthK2ErYSthK2Erx49U/vv6+3V9pHKcynEqx6kcp3KcynEqx6kcp/LFn79rn8flowuRz9+1z+Nx"
    "ub/xT+Xnv8v9+sY/lZ8/y6ivN748+fr18cY/lZ8//+/7IW9Pvn6/H/Kn8vPr4+P9kN9Pvl3eD/lT"
    "+Xn5+cta/kjla7Hw+ZHKcSrHqRyncpzKcSrHqRyncpzKw59WnsXC56eVsJWwlbCVsJWwlbCVsJWw"
    "leOvVL4WC59fqRyncpzKcSrHqRyncpzKcSrHqTx8sfIsFj4vVsJWwlbCVsJWwlbCVsJWwlaOr6l8"
    "LRY+r6kcp3KcynEqx6kcp3KcynEqx6k8fLPyLBY+b1bCVsJWwlbCVsJWwlbCVsJWju+pfC0WPu+p"
    "HKdynMpxKsepHKdynMpxKsepPPxt5VksfH5bCVsJWwlbCVsJWwlbCVsJWzl+pPIsFh6pHKdynMpx"
    "KsepHKdynMpxKsepfPHXc+3z8/H26ELk67n2+fms+by/8bPyer9e3/hZefv5kb7xs/L2/fHxxs/K"
    "+9fX+yGflffv2/shn5XfX4/3Qz4rvx+f74d8Vj4ub5eavj5S+VosfH2kcpzKcSrHqRyncpzKcSrH"
    "qRyn8vCnlWex8PVpJWwlbCVsJWwlbCVsJWwlbOX4K5WvxcLXVyrHqRyncpzKcSrHqRyncpzKcSoP"
    "X6w8i4Wvi5WwlbCVsJWwlbCVsJWwlbCV42sqX4uFr2sqx6kcp3KcynEqx6kcp3KcynEqD9+sPIuF"
    "r5uVsJWwlbCVsJWwlbCVsJWwleN7Kl+Lha97KsepHKdynMpxKsepHKdynMpxKg9/W3kWC1/fVsJW"
    "wlbCVsJWwlbCVsJWwlaOH6k8i4VHKsepHKdynMpxKsepHKdynMpxKl98+V37PB5vN6Auz7XPzyLl"
    "7QbU5bn2+VlIvN2AujzXPj9f9m83oC7Ptc/PF/LbDajLc+3zU//xfsifyp8/5fJ+yPuTb/f3Q/5U"
    "/nzk/3s/5OPJ97dLTZePVL4WC5ePVI5TOU7lOJXjVI5TOU7lOJXjVB7+tPIsFi6fVsJWwlbCVsJW"
    "wlbCVsJWwlaOv1L5WixcvlI5TuU4leNUjlM5TuU4leNUjlN5+GLlWSxcLlbCVsJWwlbCVsJWwlbC"
    "VsJWjq+pfC0WLtdUjlM5TuU4leNUjlM5TuU4leNUHr5ZeRYLl5uVsJWwlbCVsJWwlbCVsJWwleN7"
    "Kl+Lhcs9leNUjlM5TuU4leNUjlM5TuU4lYe/rTyLhcu3lbCVsJWwlbCVsJWwlbCVsJXjRyrPYuGR"
    "ynEqx6kcp3KcynEqx6kcp3Kcyhdfn2ufn5N+uwF1/V37XO9vN6Cuv2uf29fbDajr79rn9v12A+r6"
    "u/b5+db6eONn5f378X7IZ+X35fP9kM/K78f1/ZDPysfl+/2QP5U/67m3S03Xj1S+FgvXj1SOUzlO"
    "5TiV41SOUzlO5TiV41Qe/rTyLBaun1bCVsJWwlbCVsJWwlbCVsJWjr9S+VosXL9SOU7lOJXjVI5T"
    "OU7lOJXjVI5Tefhi5VksXC9WwlbCVsJWwlbCVsJWwlbCVo6vqXwtFq7XVI5TOU7lOJXjVI5TOU7l"
    "OJXjVB6+WXkWC9eblbCVsJWwlbCVsJWwlbCVsJXjeypfi4XrPZXjVI5TOU7lOJXjVI5TOU7lOJWH"
    "v608i4Xrt5WwlbCVsJWwlbCVsJWwlbCV40cqz2LhkcpxKsepHKdynMpxKsepHKdynMoX355rn8u/"
    "69sNqNtz7XP5+Pd2A+r2XPtcPq5vN6Buz7XP5fPj7QbU7bn2uXze3m5A3Z5rn59/pt/fD3l78v3f"
    "+yF/Kn/+Xfv1fsjvJ99v74d8Vv58a74d8iOVr8XC7SOV41SOUzlO5TiV41SOUzlO5TiVhz+tPIuF"
    "26eVsJWwlbCVsJWwlbCVsJWwleOvVL4WC7evVI5TOU7lOJXjVI5TOU7lOJXjVB6+WHkWC7eLlbCV"
    "sJWwlbCVsJWwlbCVsJXjaypfi4XbNZXjVI5TOU7lOJXjVI5TOU7lOJWHb1aexcLtZiVsJWwlbCVs"
    "JWwlbCVsJWzl+J7K12Lhdk/lOJXjVI5TOU7lOJXjVI5TOU7l4W8rz2Lh9m0lbCVsJWwlbCVsJWwl"
    "bCVs5fiRyrNYeKRynMpxKsepHKdynMpxKsepHKfyxffftc/PsrULkfvv2ufnq+D+xs/Kn/+81zd+"
    "Vt4vbzeg7r9rn/vj7QbU/Xft8325vh/yWfn9+H4/5LPycf14P+RP5fXfv8v7IR9Pvr5darp/pPK1"
    "WLh/pHKcynEqx6kcp3KcynEqx6kcp/Lwp5VnsXD/tBK2ErYSthK2ErYSthK2ErZy/JXK12Lh/pXK"
    "cSrHqRyncpzKcSrHqRyncpzKwxcrz2LhfrESthK2ErYSthK2ErYSthK2cnxN5WuxcL+mcpzKcSrH"
    "qRyncpzKcSrHqRyn8vDNyrNYuN+shK2ErYSthK2ErYSthK2ErRzfU/laLNzvqRyncpzKcSrHqRyn"
    "cpzKcSrHqTz8beVZLNy/rYSthK2ErYSthK2ErYSthK0cP1J5FguPVI5TOU7lOJXjVI5TOU7lOJXj"
    "VP7xf7973P99f3ch8t/vHvd/j68uRP773eP+7/HoQuS//+1x/3fpQuS//+1x//foQuS//+1x/7g8"
    "3g/53M32+e/z/ZDP3Ww/X+/vh3zuZvs58/dDPnezfd0+3g75kcq/xcJ/v3vcVzlO5TiV41SOUzlO"
    "5TiV41SOU3n408rXYuG/3z3upxK2ErYSthK2ErYSthK2ErZy/JXKv8XCf7973Fc5TuU4leNUjlM5"
    "TuU4leNUjlN5+GLla7Hw3+8e91MJWwlbCVsJWwlbCVsJWwlbOb6m8m+x8N/vHvdVjlM5TuU4leNU"
    "jlM5TuU4leNUHr5Z+Vos/Pe7x/1UwlbCVsJWwlbCVsJWwlbCVo7vqfxbLPz3u8d9leNUjlM5TuU4"
    "leNUjlM5TuU4lYe/rXwtFv773eN+KmErYSthK2ErYSthK2ErYSvHj1SexcIjleNUjlM5TuU4leNU"
    "jlM5TuU4lS/+3eP+7+vaG1D//e5x/3f56A2o/373uP/7Wfld3/in8t/1ozeg/vvd4/7veusNqP9+"
    "97j/u31+vB/y9uT75f2QP5U/p3F/P+T3k7//vR/y8fyhfX29HfIjla/Fwu8e91WOUzlO5TiV41SO"
    "UzlO5TiV41Qe/rTyLBZ+97ifSthK2ErYSthK2ErYSthK2MrxVypfi4XfPe6rHKdynMpxKsepHKdy"
    "nMpxKsepPHyx8iwWfve4n0rYSthK2ErYSthK2ErYStjK8TWVr8XC7x73VY5TOU7lOJXjVI5TOU7l"
    "OJXjVB6+WXkWC7973E8lbCVsJWwlbCVsJWwlbCVs5fieytdi4XeP+yrHqRyncpzKcSrHqRyncpzK"
    "cSoPf1t5Fgu/e9xPJWwlbCVsJWwlbCVsJWwlbOX4kcqzWHikcpzKcSrHqRyncpzKcSrHqRyn8sXP"
    "Pe4//xefbxdhnnvcf/j77SLMc4/7z//06+0izHOP+w9/v12E+d3j/u/nv9XHGz8rf5aP74d8Vv78"
    "K/P9kM/Kn6+E90M+K38+Dd8P+ax8/hcvf6TytVh47nGncpzKcSrHqRyncpzKcSrHqRyn8vCnlWex"
    "8NzjvkrYSthK2ErYSthK2ErYStjK8VcqX4uF5x53KsepHKdynMpxKsepHKdynMpxKg9frDyLhece"
    "91XCVsJWwlbCVsJWwlbCVsJWjq+pfC0WnnvcqRyncpzKcSrHqRyncpzKcSrHqTx8s/IsFp573FcJ"
    "WwlbCVsJWwlbCVsJWwlbOb6n8rVYeO5xp3KcynEqx6kcp3KcynEqx6kcp/Lwt5VnsfDc475K2ErY"
    "SthK2ErYSthK2ErYyvEjlWex8EjlOJXjVI5TOU7lOJXjVI5TOU7liy+/a5/nH5PFwuV37fPz8XF/"
    "42fl5d/bRZjL79rncnu7CPPc4/6znPt4uwjz3OP+w7fr+yFvP3z7+H4/5P3J94/3Q37/8P3z8n7I"
    "x5Pvb7fZLh+pfC0WLh+pHKdynMpxKsepHKdynMpxKsepPPxp5VksXD6thK2ErYSthK2ErYSthK2E"
    "rRx/pfK1WLh8pXKcynEqx6kcp3KcynEqx6kcp/LwxcqzWLhcrISthK2ErYSthK2ErYSthK0cX1P5"
    "Wixcrqkcp3KcynEqx6kcp3KcynEqx6k8fLPyLBYuNythK2ErYSthK2ErYSthK2Erx/dUvhYLl3sq"
    "x6kcp3KcynEqx6kcp3KcynEqD39beRYLl28rYSthK2ErYSthK2ErYSthK8ePVJ7FwiOV41SOUzlO"
    "5TiV41SOUzlO5TiVL77+rjj+Pd5ubl1/Vxw/v7zXN37+2R+Pt5tb198Vx+fl7ebW9SN/9usr+vqR"
    "P3ucP3ucP/vwp3/2+WK8fvpnw/7ZsH/2+Ct/9uvr6PqVP3ucP3ucP/vwxT/7fAlcL/7ZsH827J89"
    "fn43fH/f3/6R+twD/Pn9+Hr7R+pzD/APf7/9I/X6+93w7+vtNsT1mvMe57zHOe9xzvvwzfM+H6bP"
    "Xb07b9jzhj1v2POGPW/Y84Y97/E95/36eHzu0+W8xznvcc57nPMe57zHOe9xzvvwt+d9PvCeO293"
    "3rDnDXvesOcNe96w5w173uNHzvt8hD1y3uOc9zjnPc55j3Pe45z3OOf9P/7s3KDvf/9uX3/MhACZ"
    "CQEyEwJkJgTITAiQmRAgMyFAZkKAzIQAOHODHtev6x87BwF2DgLsHATYOQiwcxBg5yDAzkGAnYMA"
    "OwdhnLlBj3//7n+cynEqx6kcp3KcynEqx6kcp3KcysOZG/T9sw78YythK2ErYSthK2ErYSthK2Er"
    "x5kb9PMz/vt1zdwg2ErYSthK2ErYSthK2ErYynHmBv2soP5+XTM3CE7lOJXjVI5TOU7lOJXjVI5T"
    "eThzg27fj79f18wNgq2ErYSthK2ErYSthK2ErRxnbtDt6/b365q5QXAqx6kcp3KcynEqx6kcp3Kc"
    "ysOZG/SzLPn7dc3cINhK2ErYSthK2ErYSthK2Mpx5gZdvz7+fl0zNwhO5TiV41SOUzlO5TiV41SO"
    "U/nizA3aYiFzg2QmBMhMCJCZECAzIUBmQoDMhACZCQEyEwLgzA06i4XODYKdgwA7BwF2DgLsHATY"
    "OQiwcxBg5yDAzkEYZ27QWSx0bhCcynEqx6kcp3KcynEqx6kcp/Jw5gadxULnBsFWwlbCVsJWwlbC"
    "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"
    "WwlbCVsJWwlbCVsJWwlbOf5M5WuxkJ2gcirHqRyncpzKcSrHqRyncpzKwz7escVCHu+QrYSthK2E"
    "rYSthK2ErYStHF9S+Vos5PEOOZXjVI5TOU7lOJXjVI5TOU7lYR/v2GIhj3fIVsJWwlbCVsJWwlbC"
    "VsJWjm+pfC0W8niHnMpxKsepHKdynMpxKsepHKfysI93bLGQxztkK2ErYSthK2ErYSthK2Erx9+p"
    "fC0W8niHnMpxKsepHKdynMpxKsepHKfysI93sFjw8Q7ZSthK2ErYSthK2ErYStjKw9kJusVCdoLK"
    "PIUg8xSCzFMIMuNWZMatyIxbkRm3Ij8rH5e3S03ZfLrFQjafylbCVsJWwlbCVsJWwlbCVo4/U/la"
    "LGS/q5zKcSrHqRyncpzKcSrHqRyn8rCPGG2xkC22spWwlbCVsJWwlbCVsJWwleNLKl+LhezqlVM5"
    "TuU4leNUjlM5TuU4leNUHvYBsC0W8gCYbCVsJWwlbCVsJWwlbCVs5fiWytdiIQ+uyakcp3KcynEq"
    "x6kcp3KcynEqD/vA3RYLeeBOthK2ErYSthK2ErYSthK2cvydytdiIQ8Kyqkcp3KcynEqx6kcp3Kc"
    "ynEqD/tsIosFn02UrYSthK2ErYSthK2ErYStPHz5Xfs8Hm83oC7Ptc/PIuXtBtTlufb5WUi83YC6"
    "PNc+P1/2bzegLs+1z88X8tsNqMtz7fNT//F+yJ/Knz/l8n7I+5Nv9/dD/lT+fOT/ez/k48n3t0tN"
    "lw8rz2Lh8mElbCVsJWwlbCVsJWwlbCVs5fgzla/FwuUzleNUjlM5TuU4leNUjlM5TuU4lYe/rDyL"
    "hcuXlbCVsJWwlbCVsJWwlbCVsJXjSypfi4XLJZXjVI5TOU7lOJXjVI5TOU7lOJWHr1aexcLlaiVs"
    "JWwlbCVsJWwlbCVsJWzl+JbK12LhckvlOJXjVI5TOU7lOJXjVI5TOU7l4buVZ7FwuVsJWwlbCVsJ"
    "WwlbCVsJWwlbOf5O5WuxcPlO5TiV41SOUzlO5TiV41SOUzlO5eGHlVssPKyErYSthK2ErYSthK2E"
    "rYStPHx9rn1+TvrtBtT1d+1zvb/dgLr+rn1uX283oK6/a5+fr6evN35W3r/ebkBdf9c+9+/H+yGf"
    "ld+Xz/dDPiu/H9f3Qz4rH5fv90P+VP6s594uNV0/rDyLheuHlbCVsJWwlbCVsJWwlbCVsJXjz1S+"
    "FgvXz1SOUzlO5TiV41SOUzlO5TiV41Qe/rLyLBauX1bCVsJWwlbCVsJWwlbCVsJWji+pfC0WrpdU"
    "jlM5TuU4leNUjlM5TuU4leNUHr5aeRYL16uVsJWwlbCVsJWwlbCVsJWwleNbKl+LhestleNUjlM5"
    "TuU4leNUjlM5TuU4lYfvVp7FwvVuJWwlbCVsJWwlbCVsJWwlbOX4O5WvxcL1O5XjVI5TOU7lOJXj"
    "VI5TOU7lOJWHH1ZusfCwErYSthK2ErYSthK2ErYStvLw7bn2ufy7vt2Auj3XPpePf283oG7Ptc/l"
    "4/p2A+r2XPtcPj/ebkDdnmufy+ft7QbU7bn2+fln+v39kLcn3/+9H/Kn8ufftV/vh/x+8v32fshn"
    "5c+35tshP6w8i4Xbh5WwlbCVsJWwlbCVsJWwlbCV489UvhYLt89UjlM5TuU4leNUjlM5TuU4leNU"
    "Hv6y8iwWbl9WwlbCVsJWwlbCVsJWwlbCVo4vqXwtFm6XVI5TOU7lOJXjVI5TOU7lOJXjVB6+WnkW"
    "C7erlbCVsJWwlbCVsJWwlbCVsJXjWypfi4XbLZXjVI5TOU7lOJXjVI5TOU7lOJWH71aexcLtbiVs"
    "JWwlbCVsJWwlbCVsJWzl+DuVr8XC7TuV41SOUzlO5TiV41SOUzlO5TiVhx9WbrHwsBK2ErYSthK2"
    "ErYSthK2Erby8P137fOzbO1C5P679vn5Kri/8bPy5z/v9Y2flffL2w2o++/a5/54uwF1/137fF+u"
    "74d8Vn4/vt8P+ax8XD/eD/lTef337/J+yMeTr2+Xmu4fVp7Fwv3DSthK2ErYSthK2ErYSthK2Mrx"
    "Zypfi4X7ZyrHqRyncpzKcSrHqRyncpzKcSoPf1l5Fgv3LythK2ErYSthK2ErYSthK2Erx5dUvhYL"
    "90sqx6kcp3KcynEqx6kcp3KcynEqD1+tPIuF+9VK2ErYSthK2ErYSthK2ErYyvEtla/Fwv2WynEq"
    "x6kcp3KcynEqx6kcp3KcysN3K89i4X63ErYSthK2ErYSthK2ErYStnL8ncrXYuH+ncpxKsepHKdy"
    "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"
    "5TiV41SOU3k4g6Q+b8/pdr9sJWwlbCVsJWwlbCVsJWwlbOU4g6Q+Pz7+fl0zSApO5TiV41SOUzlO"
    "5TiV41SOU3k4g6Q+rt9/v64ZJAVbCVsJWwlbCVsJWwlbCVs5ziCpn4+/v1/XDJKCUzlO5TiV41SO"
    "UzlO5TiV41QeziCpf9fPv1/XDJKCrYSthK2ErYSthK2ErYStHDtI6uc79fH36+ogKZlKmUqZSplK"
    "mUqZSplKmUr4kcrL/e/X9ZHKcSrHqRyncpzKcSrHqRyncpzKF3eQ1FksdJAUnJER44yMGGdkxDgj"
    "I8YZGTHOyIhxRkaMMzLicAZJncVCB0nBVsJWwlbCVsJWwlbCVsJWjjNI6iwWOkgKTuU4leNUjlM5"
    "TuU4leNUjlN5OIOkzmKhg6RgK2ErYSthK2ErYSthK2ErxxkkdRYLHSQFp3KcynEqx6kcp3KcynEq"
    "x6k8nEFSZ7HQQVKwlbCVsJWwlbCVsJWwlbCV4wySOouFDpKCUzlO5TiV41SOUzlO5TiV41QeziCp"
    "s1joICnYSthK2ErYSthK2ErYStjKsYOktljIICmZSplKmUqZSplKmUqZSplK+JHKs1h4pHKcynEq"
    "x6kcp3KcynEqx6kcp/LFHSR1FgsdJAVnZMQ4IyPGGRkxzsiIcUZGjDMyYpyREeOMjDicQVJnsdBB"
    "UrCVsJWwlbCVsJWwlbCVsJXjDJI6i4UOkoJTOU7lOJXjVI5TOU7lOJXjVB7OIKmzWOggqXEGMp0v"
    "3U4wOt9SHflzPtY7I+d8DmaozD44MoVlv2kdW3L+anZsCZwXlI/zgvJxXlA+zgvKx3lB+TgvKB/n"
    "BeXjvKD8cMaWnL+aHVsCWwlbCVsJWwlbCVsJWwlbOc7YkvNXs2NL4FSOUzlO5TiV41SOUzlO5TiV"
    "L+7L5s+PuC+bh/Na2XFeKzvOa2XHea3sOK+VHee1suO8Vnac18oezsvmz4+4L5uHrYSthK2ErYSt"
    "hK2ErYStHOdl8/sR52XzcCrHqRyncpzKcSrHqRyncpzKF/cVwedH3FcEw3kZ4DgvAxznZYDjvAxw"
    "nJcBjvMywHFeBjjOywAP5xXB50fcVwTDVsJWwlbCVsJWwlbCVsJWjvOK4P2I84pgOJXjVI5TOU7l"
    "OJXjVI5TOU7li/tix/Mj7osd4bzCaZxXOI3zCqdxXuE0ziucxnmF0zivcBrnFU6H82LH8yPuix1h"
    "K2ErYSthK2ErYSthK2Erx3mx437EebEjnMpxKsepHKdynMpxKsepHKfyj99ex/X6Eb+9jgvOizfG"
    "efHGOC/eGOfFG+O8eGOcF2+M8+KNcV68cTiv43r9iN9exwVbCVsJWwlbCVsJWwlbCVs5zuu49iPO"
    "67jgVI5TOU7lOJXjVI5TOU7lOJWH8zqu1z8N317HBVsJWwlbCVsJWwlbCVsJWznO67he/9J9ex0X"
    "nMpxKsepHKdynMpxKsepHKfycF7H9fqH+9vruGArYSthK2ErYSthK2ErYSvHeR3X6zrE2+u44FSO"
    "UzlO5TiV41SOUzlO5TiVh/M6rtdllbfXccFWwlbCVsJWwlbCVsJWwlaOfR3XuUrU13HJVMpUylTK"
    "VMpUylTKVMpUwo9U/l306uu45FSOUzlO5TiV41SOUzlO5TiVL+7ruM5ioa/jgvPijXFevDHOizfG"
    "efHGOC/eGOfFG+O8eGOcF28czuu4zmKhr+OCrYSthK2ErYSthK2ErYStHOd1XGex0Ndxwakcp3Kc"
    "ynEqx6kcp3KcynEqD+d1XGex0NdxwVbCVsJWwlbCVsJWwlbCVo7zOq6zWOjruOBUjlM5TuU4leNU"
    "jlM5TuU4lYfzOq6zWOjruGArYSthK2ErYSthK2ErYSvHeR3XWSz0dVxwKsepHKdynMpxKsepHKdy"
    "nMrDeR3XWSz0dVywlbCVsJWwlbCVsJWwlbCVY1/HtcVCXsclUylTKVMpUylTKVMpUylTCT9SeRYL"
    "j1SOUzlO5TiV41SOUzlO5TiV41S+uK/jOouFvo4Lzos3xnnxxjgv3hjnxRvjvHhjnBdvjPPijXFe"
    "vHE4r+M6i4W+jgu2ErYSthK2ErYSthK2ErZynNdxncVCX8cFp3KcynEqx6kcp3KcynEqx6k8nNda"
    "ncVCX2s1zuuhzpduXw81zmuWzpdXX7M0zuuKzpdAX1c0zmt/zodpX/sz9vU5+1DK63PgR/7X55f7"
    "kf/1i/samvNL0tfQwNlwPs6G83E2nI+z4XycDefjbDgfZ8P5OBvOD+c1NOeXpK+hga2ErYSthK2E"
    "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"
    "Kzg54+SMkzNOzjg54+SMk3M4z1edr+g+XwWbA5sDmwObA5sDmwObM/b5qn0X5/kqmRyZHJkcmRyZ"
    "HJkcmRz4OzmvL908XyUnZ5yccXLGyRknZ5yccXIO+3wV364+XyWbA5sDmwObA5sDmwOb8+K3p5pe"
    "365vTzXB3r+EvX8Je/8S9v4l7P1L2PuXsPcvYe9fjvNU0+tL9+2pJjiV41SOUzlO5TiV41SOUzlO"
    "5eE81fT6Ln57qgm2ErYSthK2ErYSthK2ErZynKeaXl/Rb081wakcp3KcynEqx6kcp3KcynEqD+ep"
    "ptc399tTTbCVsJWwlbCVsJWwlbCVsJXjPNX0+kJ/e6oJTuU4leNUjlM5TuU4leNUjlN5OE81vb7n"
    "355qgq2ErYSthK2ErYSthK2ErRz7VNP5+u9TTTKVMpUylTKVMpUylTKVMpXwdyr/VgV9qklO5TiV"
    "41SOUzlO5TiV41SOU3nYp5pYLPhUk2wlbCVsJWwlbCVsJWwlbOXhPtV0Fgt9qgn2/iXs/UvY+5ew"
    "9y9h71/C3r+EvX8Je/9ynKeazmKhTzXBqRyncpzKcSrHqRyncpzKcSoP56mms1joU02wlbCVsJWw"
    "lbCVsJWwlbCV4zzVdBYLfaoJTuU4leNUjlM5TuU4leNUjlN5OE81ncVCn2qCrYSthK2ErYSthK2E"
    "rYStHOepprNY6FNNcCrHqRyncpzKcSrHqRyncpzKw3mq6SwW+lQTbCVsJWwlbCVsJWwlbCVs5din"
    "mrZYyFNNMpUylTKVMpUylTKVMpUylfB3Kl+LhTzVJKdynMpxKsepHKdynMpxKsepPOxTTSwWfKpJ"
    "thK2ErYSthK2ErYSthK28nCfajqLhT7VNM5TTedLt081jfNU0/ny6lNN4zzVdL4E+lTTOE81nQ/T"
    "PtU0zlNN50OpTzWN81TT+eXuU01jn2raL0meaoK/879+/WXLU02wTzXxQ/Opphdf+1TT5fvr9818"
    "1z7VJOf+5Tj3L8e5fznO/ctx7l+Oc/9ynPuX49y/POxTTZf79+8bBa99qkm2ErYSthK2ErYSthK2"
    "ErZy/JnKr983IV77VJOcynEqx6kcp3KcynEqx6kcp/LFuRe9H3HuRcu5iD7ORfRxLqKPcxF9nIvo"
    "41xEH+ci+mHvRe9nmXvRsjmwObA5sDmwObA5sDnjz+ScH9pncsbJGSdnnJxxcsbJGSdnnJw/7i2O"
    "80PrLQ45FzPGuZgxzsWMcS5mjHMxY5yLGeNczBjnYsZhb3Gcn2VvcchWwlbCVsJWwlbCVsJWwlaO"
    "P1N5fsSfqRyncpzKcSrHqRyncpzKcSrHqXxxLkztR5wLU3KWoOMsQcdZgo6zBB1nCTrOEnScJeg4"
    "S9DDXpjajzgXpmQrYSthK2ErYSthK2ErYSvHn6k8P+LPVI5TOU7lOJXjVI5TOU7lOJXjVL44/5zY"
    "jzj/nID958T+U+WfE/Bn/tfnkJ/5Xz/5/wNNexKI")


def aerial_listing(year, cache, feedback):
    """Tile paths (relative to the bucket) for one year, cached."""
    path = os.path.join(cache, f"drapp_{year}_tiles.txt")
    if os.path.exists(path) and time.time() - os.path.getmtime(path) < 30 * 86400:
        with open(path) as f:
            return f.read().split()
    feedback.pushInfo(f"Listing DRCOG {year} aerial tiles (first run only)...")
    keys, marker = [], ""
    while True:
        xml = _get(f"{AERIAL_BUCKET}/?prefix={year}/&marker={urllib.parse.quote(marker)}").decode()
        page = re.findall(r"<Key>([^<]*)</Key>", xml)
        keys += [k for k in page if k.lower().endswith(".tif")]
        if "<IsTruncated>true" not in xml or not page:
            break
        marker = page[-1]
    os.makedirs(cache, exist_ok=True)
    with open(path, "w") as f:
        f.write("\n".join(keys))
    return keys


def aerial_tiles(year, rect, cache, feedback):
    """[(key, is_quarter)] of one year's aerial tiles overlapping rect (EPSG:6428)."""
    import base64
    import zlib
    grid = {}
    for row in zlib.decompress(base64.b64decode(AERIAL_GRID)).decode().split("\n"):
        name, left, top = row.split(",")
        grid[name] = (float(left), float(top))
    hits = []
    for key in aerial_listing(year, cache, feedback):
        name = key.rsplit("/", 1)[-1][:-4]
        quarter = name[-1] in QUARTER
        whole = name[:-1] if quarter else name
        if whole not in grid:
            continue
        left, top = grid[whole]
        size = 5280.0
        if quarter:
            dx, dy = QUARTER[name[-1]]
            left, top, size = left + dx, top - dy, 2640.0
        if QgsRectangle(left, top - size, left + size, top).intersects(rect):
            hits.append((key, quarter))
    return hits


def aerial_public(key):
    """True if the tile can be read (DRCOG sometimes lists a year before opening it)."""
    req = urllib.request.Request(f"{AERIAL_BUCKET}/{key}", headers={"Range": "bytes=0-15"})
    try:
        with urllib.request.urlopen(req, timeout=60):
            return True
    except urllib.error.HTTPError as e:
        if e.code in (401, 403):
            return False
        raise


def write_aerial(rect, out_folder, prefix, year_choice, res, cache, feedback):
    """Mosaic DRCOG aerial over rect (EPSG:6428) to a JPEG-compressed GeoTIFF.
    Only the rows the AOI needs are read straight from S3. Returns (path, year)."""
    years = AERIAL_YEARS if year_choice == "Latest available" else [year_choice]
    hits = []
    for year in years:
        hits = aerial_tiles(year, rect, cache, feedback)
        if not hits:
            feedback.pushInfo(f"No {year} aerial covers this AOI")
            continue
        if not aerial_public(hits[0][0]):
            feedback.pushInfo(f"DRCOG's {year} aerial is listed but not public yet")
            hits = []
            continue
        break
    if not hits:
        feedback.reportError("No public DRCOG aerial covers this AOI; aerial skipped")
        return None, None
    out_path = os.path.join(out_folder, f"{prefix}_aerial{year}.tif")
    names = sorted(k.rsplit("/", 1)[-1][:-4] for k, _ in hits)
    opts = {"GDAL_DISABLE_READDIR_ON_OPEN": "EMPTY_DIR",
            "CPL_VSIL_CURL_ALLOWED_EXTENSIONS": ".tif",
            "CPL_VSIL_CURL_CHUNK_SIZE": str(4 * 1024 * 1024),
            "GDAL_HTTP_MAX_RETRY": "4", "GDAL_HTTP_RETRY_DELAY": "2"}
    old = {k: gdal.GetConfigOption(k) for k in opts}
    for k, v in opts.items():
        gdal.SetConfigOption(k, v)
    try:
        # whole tiles first so the finer quarter tiles win where they overlap
        srcs = [f"/vsicurl/{AERIAL_BUCKET}/{k}" for k, q in sorted(hits, key=lambda h: h[1])]
        vrt = gdal.BuildVRT("/vsimem/drcog_aerial.vrt", srcs, bandList=[1, 2, 3],
                            resolution="highest")
        if vrt is None:
            raise QgsProcessingException("Could not open the aerial tiles: "
                                         + gdal.GetLastErrorMsg())
        res = res or vrt.GetGeoTransform()[1]
        feedback.pushInfo(f"Aerial {year}: {len(hits)} tile(s) at {res * 12:g} in: "
                          + ", ".join(names))
        snap = lambda v, up: (-(-v // res) if up else v // res) * res
        bounds = (snap(rect.xMinimum(), False), snap(rect.yMinimum(), False),
                  snap(rect.xMaximum(), True), snap(rect.yMaximum(), True))

        def progress(pct, msg, data):
            return 0 if feedback.isCanceled() else 1

        feedback.pushInfo("Downloading aerial (only the AOI rows are read)...")
        ds = gdal.Warp(out_path, vrt, format="GTiff", outputBounds=bounds,
                       xRes=res, yRes=res, resampleAlg="average" if res > 0.25 else "near",
                       multithread=True, warpMemoryLimit=512, callback=progress,
                       creationOptions=["COMPRESS=JPEG", "PHOTOMETRIC=YCBCR",
                                        "JPEG_QUALITY=90", "TILED=YES",
                                        "BIGTIFF=IF_SAFER"])
        vrt = None
        gdal.Unlink("/vsimem/drcog_aerial.vrt")
        if ds is None:
            if feedback.isCanceled():
                return None, None
            raise QgsProcessingException("Aerial download failed: " + gdal.GetLastErrorMsg())
        ds.SetMetadata({"SOURCE": f"DRCOG DRAPP {year} aerial imagery",
                        "TILES": ", ".join(names)})
        # overviews so the image draws quickly when zoomed out
        gdal.SetConfigOption("COMPRESS_OVERVIEW", "JPEG")
        gdal.SetConfigOption("PHOTOMETRIC_OVERVIEW", "YCBCR")
        levels, n = [], 2
        while max(ds.RasterXSize, ds.RasterYSize) / n >= 256:
            levels.append(n)
            n *= 2
        if levels:
            ds.BuildOverviews("AVERAGE", levels)
        ds = None
    finally:
        for k, v in old.items():
            gdal.SetConfigOption(k, v)
        gdal.SetConfigOption("COMPRESS_OVERVIEW", None)
        gdal.SetConfigOption("PHOTOMETRIC_OVERVIEW", None)
    return out_path, year


def gaussian_blur(z, valid, sigma_px):
    """Nodata-aware Gaussian blur (normalized convolution); NaN outside valid."""
    r = max(1, int(np.ceil(3 * sigma_px)))
    k = np.exp(-0.5 * (np.arange(-r, r + 1) / sigma_px) ** 2)
    k /= k.sum()

    def conv(a):
        for axis in (0, 1):
            pad = [(r, r) if i == axis else (0, 0) for i in range(2)]
            p, n, out = np.pad(a, pad), a.shape[axis], np.zeros_like(a)
            for i, w in enumerate(k):
                out += w * (p[i:i + n, :] if axis == 0 else p[:, i:i + n])
            a = out
        return a

    num = conv(np.where(valid, z, 0.0))
    den = conv(valid.astype("float64"))
    with np.errstate(invalid="ignore", divide="ignore"):
        return np.where(valid & (den > 1e-6), num / den, np.nan)


def chaikin(xy, closed, iters=3):
    """Chaikin corner cutting; open lines keep their end points."""
    for _ in range(iters):
        a = xy[:-1]
        b = np.roll(a, -1, axis=0) if closed else xy[1:]
        mid = np.empty((2 * len(a), 2))
        mid[0::2], mid[1::2] = 0.75 * a + 0.25 * b, 0.25 * a + 0.75 * b
        xy = np.vstack([mid, mid[:1]]) if closed else np.vstack([xy[:1], mid, xy[-1:]])
    return xy


def write_contours(dem_ds, out_path, srs, interval, index_every, smooth_ft=0.0,
                   min_loop=0.0, feedback=None):
    """Contour dem_ds into a shapefile with ELEV, INDEX, UNITS. With smooth_ft > 0
    the DEM is Gaussian-blurred (sigma in ft), closed loops shorter than
    min_loop are dropped and lines are Chaikin-smoothed."""
    band = dem_ds.GetRasterBand(1)
    res = abs(dem_ds.GetGeoTransform()[1])
    if smooth_ft > 0:
        z = band.ReadAsArray().astype("float64")
        valid = z != NODATA
        zs = gaussian_blur(z, valid, smooth_ft / res)
        mem = gdal.GetDriverByName("MEM").Create(
            "", dem_ds.RasterXSize, dem_ds.RasterYSize, 1, gdal.GDT_Float32)
        mem.SetGeoTransform(dem_ds.GetGeoTransform())
        mem.SetProjection(dem_ds.GetProjection())
        mb = mem.GetRasterBand(1)
        mb.SetNoDataValue(NODATA)
        mb.WriteArray(np.where(np.isnan(zs), NODATA, zs).astype("float32"))
        band = mb

    tmp_ds = ogr.GetDriverByName("Memory").CreateDataSource("c")
    tmp = tmp_ds.CreateLayer("c", srs, ogr.wkbLineString)
    tmp.CreateField(ogr.FieldDefn("ID", ogr.OFTInteger))
    tmp.CreateField(ogr.FieldDefn("ELEV", ogr.OFTReal))
    cb = None
    if feedback is not None:
        cb = lambda pct, msg, data: 0 if feedback.isCanceled() else 1
    gdal.ContourGenerateEx(band, tmp, options=[
        f"LEVEL_INTERVAL={interval}", "ID_FIELD=0", "ELEV_FIELD=1",
        f"NODATA={NODATA}"], callback=cb)

    shp_drv = ogr.GetDriverByName("ESRI Shapefile")
    if os.path.exists(out_path):
        shp_drv.DeleteDataSource(out_path)
    ods = shp_drv.CreateDataSource(out_path)
    lyr = ods.CreateLayer(os.path.splitext(os.path.basename(out_path))[0], srs,
                          ogr.wkbLineString)
    fd = ogr.FieldDefn("ELEV", ogr.OFTReal)
    fd.SetWidth(12)
    fd.SetPrecision(3)
    lyr.CreateField(fd)
    lyr.CreateField(ogr.FieldDefn("INDEX", ogr.OFTInteger))
    uf = ogr.FieldDefn("UNITS", ogr.OFTString)
    uf.SetWidth(6)
    lyr.CreateField(uf)
    tf = ogr.FieldDefn("TYPE", ogr.OFTString)
    tf.SetWidth(8)
    lyr.CreateField(tf)
    step = interval * index_every
    n = 0
    lyr.StartTransaction()
    for f in tmp:
        g = f.GetGeometryRef()
        elev = f.GetField("ELEV")
        if smooth_ft > 0:
            pts = np.array(g.GetPoints())[:, :2]
            closed = len(pts) > 3 and np.allclose(pts[0], pts[-1])
            g = g.Simplify(res / 2)
            pts = np.array(g.GetPoints())[:, :2]
            if len(pts) > 2:
                line = ogr.Geometry(ogr.wkbLineString)
                for x, y in chaikin(pts, closed):
                    line.AddPoint_2D(float(x), float(y))
                g = line.Simplify(res / 20)
            if closed and g.Length() < min_loop:
                continue
        o = ogr.Feature(lyr.GetLayerDefn())
        o.SetGeometry(g)
        o.SetField("ELEV", elev)
        r = round(elev / step, 6)
        o.SetField("INDEX", int(abs(r - round(r)) < 1e-6))
        o.SetField("UNITS", "ftUS")
        o.SetField("TYPE", "SMOOTH" if smooth_ft > 0 else "RAW")
        lyr.CreateFeature(o)
        n += 1
    lyr.CommitTransaction()
    lyr = ods = tmp = tmp_ds = None
    return n


# Built-in styles (zlib + base64 of the company .qml files), so the tool works
# without access to the L: drive:
#   QGIS_Sym_Raster_Elevation.qml and QGIS_Sym_Contour_5_Black_ELEVATION_CAD.qml
BUILTIN_DEM_QML = (
    "eNrtfVtzG0ey5vv8Ci33YR4Woup+GdGKGGvsExNhjb2WZ06c2Nhg9JXCDkhwANC2vN7/vpnVjarO"
    "ZhVLF3sfNo4vEgF0f6jOysr88qvs5tV/+cu3r3/4j+++evavm+3x2Xd///Kbv75+9sd3p9P9n168"
    "uD103WW3v32BH172p/6Pz/749j/e/vDVmz+++sNVOONdc3zbNbvhy+Y49P/YHrftdrc9vf9619x8"
    "ccEunt02P4fPw4sfh8Nxu7/74kJeKnXJ9fO3+93+9O7hcHfxrHk47b8fxsNwfPdm38Pxf9kem3Y3"
    "9OSjH7a3E9Tt9m7G5cN/Y+7i2fH0fje8bk7Dzf6wHY5fXHzTvB8Or/d34/bm4dCc4Ht/ffv+toVv"
    "vHn/65vm/oft/fHXP59Oh237cBp+wO/69fvhrh8O27ubX18/HE/72+8O+/vhcAK8X38Ybu/3h2b3"
    "61e74ccJ7m/703C8ePWHZ8+uRrjeI/4EP/+1H+5O23GLiK/41Qvyejrk++F2/+P58/Ri+vDt0By6"
    "d+ENdvVi8Wr6+LvDFr4/fHb+EUfwIg7h6jQP9dltMCRYa7gLpgw/j8Opm00Mr9rmrv/bw207HMCS"
    "F/NXjNufh/775u5m/k5463hqDqdXVy+mv8/vgrngPfxzOvEFPfPqxXko4dVwtlz4Vvy+eYTfD/cw"
    "uWClYzTu24fD2HQDHfrxPH8wu9s7+PCX/Tgeh1P48Jfj7A/nq+ibU/O8H0Y4sn9+H2cyDv7b+zCW"
    "0/t7OAsc4uL8SfrsrkF3wz/BeZvdA7y4mE/4729P6CgXL0pnpW8sH4NQEbnb73ZDh58Wv+PqxXT6"
    "2dxPXuIVvDFudwOaavL8NJvh5bNmd/+uCfPQ7bb316f99fDzCaYhvDXuD91wfXh3CNadxnse2C5Y"
    "fzzAm9ewttDqcMz2eN3cbW/hdZiuxUXjOK/ncV4/noradHz6lHzotHz+1DyenjRFT1761Q4DFcxA"
    "c4So9XZ7ez9N2cWz3b775+z59+HD5UqGGdrCX//bD/3YN1o/F7q1zxVv+fOmGe1zNjDfd9wYZs3/"
    "ufh0Sze77c3ddd8c313fN6fTgLF6tgr7KMN3zX2I0fH0478emsPwcRghKuNgIop+KT4R4vq2ub9+"
    "uNuerkPkiIjy5z+xTfz3U8EROEK+efNRMEtrX08h7hONnkH6HS479y2fdf2H5qfr7d1x2w/X9/vd"
    "+5v9pzrd/9oDDPG6dvhx2H0UBga7a4gA+0ME4UpvnNjAn0LrzeGm/RO71MYZYfWGXUrB8QX8xK1R"
    "lpkN//gvXK2V/W7bfzzIT9v+lJYKuzSfCPFZs/lZDvy7+exv4KZ4xDVkWHD7T7w6OOT2ut8CqbqD"
    "XAs86rfC+R0M9vg7Psd2FC2wyt/k2gPS737107d81vX/NDT/vKaB8w6izOEOaqRPtMTDEeJUyEDX"
    "JEV+HMq04D/fgo/J0IcRwTpB+Rwy+OF08LcghAUrfAApfBFYYeL9xwWBv3pRYPZnxv/1drf7jRk/"
    "wO7+k/H/foz/62DfD2L82jrejco/71qrnitv5fNmMOZ5b7Ud+9F2RrSfw/jb/aEfDte/VRx4xJH/"
    "HzKp34L+renL5v8fArN/OGXIrdSb6b80I1xaoZXf5H7in/SVdFbu9p8Esqa3wnw6zGcZ8mPJ+n/m"
    "xt89N9IcePUiio/h5USTHilmRePSy/33N2+/bLp/3hz2D3d90JnjxY/N7hg1jXa/3y3EuzXGdw/t"
    "bnt89xe44Lf7B8i9fz/sPh5ouG2Hvh/6f9/2N8Pp+KKDQWW49BbeLCBsJ4H6/QsgAJDL47n/wL8K"
    "c7icu6sXOXNe3QaNfZm/Xl29mN4Mn99v74fnTyuYHzgfH+bkdef+HKemBqldW7j4RNp+hClIDn0Y"
    "jg1wAgBPxpvd4Zf9/nbo/3r3fTzkzXB6t4cD7oYGzjv9bdjevGvBm87Hfvtw+pCDb5ufv8XtmfnA"
    "Ly5UujA6wKtDc4R65RC2SoDGBEr5ZRD0n/OLJO3f7fH6X2NqSZNyBOzdgMfcH4eHfj9nnkCFtuO2"
    "Cyv0zfbuiwstjbiURgsu/aMDmp/hAMXUpZDMcS8unu3vm257ep/k/zjQHw7N3fEerveue59m+naL"
    "KN8etjfbJXnbbW+3p+Or1w+3Dzv4qh+H1w8niDfTu+mwiTS/+vt9j9T3dXP3Y3OEEDO9mw6DMvH0"
    "5657ODTd+1dfHU8TUw6bKOn9dHi3/NZv9j+BxdklE7i8Hn1QOOvv9/fhLO9WZ00fLIfW/2X48eum"
    "O+0PrwQOafE6RtaclWazHt81PR0HTiXUB/fTJ6HACPFn17TD7rvD0G2nzT/xaDrDJhAPm3rb24fb"
    "f8zKbvIA5/EfE9x0eQRxgTCA72EAPwRX++vffvjq++++/ebPP3z1F8qG40jnhf4/jiH6/s+zk94c"
    "mn4LM3nxeak3fA2PEUS5DXcb7Ze0yjkhtQQyxSzT8AJ+EjIQqyqtyn6bSLxaAKneyMWXKeuU5Aq/"
    "LJDq8LU88OqP/rJ+ezgHw3N87H76aIxjdxhOwwfLFI/kt3mqI0Cct4/DOd4PXcQAW33s6af9/UKx"
    "uWRMembkS802gm+MXc63NwxmAQ2PEy+QRgsodZTmG/4SjnkJZvwTQkCJJ/RLeFuojVULCHQR5hXO"
    "G57sGWCuTobPwLFearERduP48mQYmuChnAruhiORwQPWENrg18uNZBvnCELwIkSYzwMEpZl3KwCv"
    "wY9fanBBufHLUkLMLgcIAq/DIcJcSSwRhFTSwhigEoGqjwkCcfZfHgyBlaJanW3hdLCB2UjAZZ6c"
    "HWYBz9Y4ArSoysyBDDNgN0psOCdXEKYObcexJtU4i8EEbDUIqWGgYASH5S0XZCamL0x1La7PjB3R"
    "lXAYfoOrVJCpmAMFhhGFP8NPGt2BrTCU8Ab8wbANuCSXxJvClYRxRNfUOBdgb4phHEwGeBr4BCRk"
    "AgEupfHLk2/ozJVo9Gn50ogNTAon9b4Iw8f5THNz1gAoxjwMiWGUa2JQFSLoZmkXjSMzK7/STnvw"
    "DMCAocDHeYw4InOOkEsMnBKjNvAfN8QxZy9Y/mRmE1MAozBEgOdCfOAkRszWT4EBIDITYif/BAQL"
    "k2pFFmH2KEDI+ZZVAuOEMRu4Um7pIEJmQgwXhoEYc9ShGCFOIQRMFY01CSKGK4tGkasJcRCV0DHs"
    "xmKGJBMSTSBjvLJz1KAYMKfoGA7jHfdkHAb/sYtIBxgqxM0VhncYMhAD5pXGrIQRY5ad1z7BiKMA"
    "bO/zCFFAsWgLsZpXD+EMPcNvHJzPlglcRI4g5/EDxrxslxic8RnCg1swm4cI56GHu4yHc1xqPkBA"
    "uOC8AHGW6dzj8MknW4BzehgAJ0EnuqWcLQAIcxQhEFwKxxGCM8ylLo8xL3LAeLxM5lQYIMAWNARH"
    "CHQrN08QOVvAVajpbHAHkb8IFROamxkWxdATAFhB2ALAOei5TDqHoA854CVmaA5WgIS8xDhTOhWD"
    "ns+kgGBIOWGAR0mZx4hBzwcwvcIwlvsJA4xB5MEFRox7fpZuCYYKoTNgwGxKl8eIq97L8M8KQwG1"
    "CBgCbKEK9ohe6meKQDHCUg8YYAsl8hiRo/lMvADyINXkHGB3oQrOMc8oYEwZbYVhZvfAzK5MFuKc"
    "0wEiE3K4wdUeMNA1lCtgTIEXMB5TLT4lowCBnsHyEFGK95m4BTnMQ8AIGOgZvIBxjp5+piwEA9Yq"
    "hk8YXfAMkY06OlI+P1dPFAN3RwJG8AxZwDjHT5+hCNxOfAnWkMLzVTaO6xhAfS4GO6khdGBACVRH"
    "ZbNa2ujIY9iQWvk8qbncqs9zQc/0uNKQHPB5NjPsQJ/Ntzo1EHekNrPxcvTGPDoL7OhfBkb16HIT"
    "l4oEMXe5YmY0gKzdGiOSTBODZR4DeRHSZVgX6+mPITLFl8zsY8zHygFm38i1F0ZGFseTc0KB8UVh"
    "8cHNo8UQx28i28wtBhFmH2Owces1GcsfE/0gtyaFEMAlsIqDlbUODXEqTIqUj0NDQJBYh3KLgdKu"
    "KlETg6XP8HVIVsgiENNiiCQ7SjFtm8gw/bykKEYoA5GfWLcKs6nuMdP1F8IsJBokEhBfuWOrcM8j"
    "BbGRYubCvZjIMnw/LO1V2uGR0UWGmcs6EOCRTmA96fQq+6VK0sYFmst+sEDgqznW5HSDbr5sOD/y"
    "y1wGhiWBbAI5uGcrJpDK4Riwc0RA6FDIob8iv5RL7+bnE23E8rNZCYThyCXgCgLPJmVt2mC00SYu"
    "U3qgZ4I1JHJ15FaGYEyWA4wzmJu9jEJgsHspxUTWBTFGnAabSGqmipqFBrQC4yuGyWPKtFHoy/FM"
    "YS1SCczfSPgJ0U0yi40VeoboilCHoSGRqXJijJj7XZR/3Bx7KATKFS+RpALbEJxYI64NF4OPyxS2"
    "gavKlzgZSFY5WSWRx7gooJx/IhheIJUIGGIaSw4jRvPziChGEAqQmOF1sOVSYTFWuKh+nC2zxJBB"
    "hXuJrB8JL1GgkgLnYnazmWSCARCiRsBAu7I8RsyrNpMJJFa3asLwk7NnMc6pwD4O4yGxIoDA6ljl"
    "ASKzsZkwLANJnDDEtPBzGDGXnNc/wZgK/YCBYdQXMM4pxWZiqMQ47MPECgznNj+xMaXYTAyV82LR"
    "oSILsTiHEZm7zQhiMlxMcFKBqoXIO2lSPjKBVMqgROGilWxKTZlF6yOazURSKT1SDahSMBCHFLkI"
    "HdN3phicEiXBCBkWIxgayupsBPMRzGQiqVQoW2AkFRiQiRyVIqmPsSynR81qKeqTmBgsywZ0H0dk"
    "MpFU6qBbwAoSqBpT8T0mtTigjLAmJyUJJU6JFFBlE6SP4zHz+icYJggXyDMw0RqeTfQ+Jjpz3vIh"
    "GHbmG8g1Jkb8iG/4WAudaTGBsEG+QNKGYZpQ+USdfNQIZ0pIIXTYx0DOQphwkot9rKV0hpBLG9QL"
    "JOIYUQoc1EfD6gyPDexNIp1G+reSjlM5EBlQTjqWLqgXWBSg69KKP6YBH2s6naGRsxaPVQFSSape"
    "JDIfJ1jn4pcP6gU6JlJaqqKkuiTWhTqjdspJqLRTuc+lyNba/uwkOrPBo9gkXqgJgu4rJMkiQmQ0"
    "pVnKQU7uJwkkIiSx1qfdjYy0pYJS+TIET9RAlhciH8kNaQeTYgTxIgRxNslKCSNFjYSR2W5TPIgX"
    "ISHx1WZPklp9XDK5zR41FWx+Khk5kUxlWvORB6oMe1KBWr8MGR4wCPNJUukCI8Oe5s0ejmQUKz9C"
    "fWRatbH8Uhn5V8mgXkwny9XuW9I7FyCr08ES06ab2vjlVahUeZ9HIjOUR4VZfRnESoRYXsNCpUwY"
    "jylPUAklQNgJglxBKpsTRIb0KBVUjWnnTm0IYVFpoSWMTN2Iw4B1cl4gZHsjronFtgA9N6gZ5+Xp"
    "low8LsmwKfE4j2GtCUHiHB3I1kyMCIXtX2WCfsHlNFhCKvSZUC02Zei5uAzOW4SETJx3BRdbQuRM"
    "G+SKSXPTuCe17AieZ2exI0XPDToFnyVUS652NuwmabvkVBdEikkoUxtDLjYutTTJIkM7UE7Gq9aT"
    "v5rlJBt69ux69OwgT0x7kWFXcXH2YrEljEz48UGe4KG9RG7M0ngmlltpwYpMAah80CcmvgIYSyOa"
    "tL+QMDJ7NmCEMH6xMUv+ZtKijSYVmQiow4b3y4m4iQ1hPSbSyATxOJbP28zcTMFcLxmgSQk2xnKR"
    "iaGaB3liorF8Q/aITVr3CSNDvvSk7U90mm0I+VooXjGqi0wVq4MY+zJszYIHE0XUxNIi5ViRCeW4"
    "S4FxwE1sgWAsFK9zps9DBHli0r3shoiqC8UrchaRIZJzFMQ0DWuUQqT6IObJPETQJ4L2BcYjdHQh"
    "ekUKJzI1vZ5ac4L2BVySYsSJjUwyC6GCPMH9RGkpRDwzMdo8xhQlMbHBCqAYiSycB5SFCI4OEC4U"
    "CBQiekQqEPIYkzqBsgQEbIqRCoRo2zzGpE6gcAWHU4xEN+LGTxYDV0oQaSDjEISkWKWiLY8wyRNI"
    "meRqXpNilerPLIad5Ak+6aLER5NilergrI/aSZ7gkzBKMRZbtOd1l8eY5AmkoVDXU4wYR10UKrIY"
    "bpInkP2I1apPalOSJ7LLfmqUQdEJtZYVxplBJakljzHJE8ig4IJJFEyCU5J8slEwFORBnYX/KURc"
    "s+mnPESQJ0SQfPgKI+7ypgHlMMzUVRE28cEkJCkkrSgZJpcUzNRWgdOKU7PCiMpT6iLKYkz2QL0G"
    "XIQkuORYyVFyCc5MnRVB/geOTTGigyd5NI8RBIqwDcFXiTaJNO6ccbMQU38FrnoB1QLJ9mm9u1ji"
    "Z9J9iBxYiTO7Oj/Wfi5SqOz5QZ/A8IcBaAURNw9iGMpBTM0VGMgxClKIuB+S2FsOIYgTYWMK6rYV"
    "Qmz1eYr2mKkcDwKJX5sy7Q0lupGDCNJE0Ef82poxq8YNlSxCECaCOuLXxkwbXCnLZyCmroogjvi1"
    "MSPDSHk2CzFZwoUtLuqXcWspRoucW04tFUHXALKxQjin1kQ58hhBlgiaBCwEipG2HFNazGIEWSJo"
    "EuA6JFok8mnjWstGi6mnYsIQNPItMFJSy0W+qaciaBJ2RUMTF7dRp84lAjP1VEwYtoRhnkxIZuqp"
    "CIqEVTQx+sV2cuysziTGeVtIBo2a0IQFgn2KeJmptwIrNSwyyOZ+qtFSqSFWZwdZYjrbbsi+/uLs"
    "c+zjGUnVTL0WE4TaKJ+HiAmAZ/al5u7RCYNviCy7wFh0GD/ucrBTr0XAwBZnm8dI3dYZocdOzRYT"
    "hqZ3AS8wUtP5+S5gghHUiglDbkiHwAJjE3VzevLkECp0yiiZPTfJADwjLdupzSJgqNAunsWIgYNn"
    "urjs1GcxYcCc5p1Kx8jJM2qVnbotgnMDgPRZ59axMOGZLTo77QUFDMiq0uUxYlXBM4qXnbotwlLH"
    "+4htdqmnVjD+eCto7kyeIAS9FXkBEek8z4hnduq2CJEPwoFU2cinI2PimZ3Cc+QE+ks6JRZScIxY"
    "PKPU26nbYlK35Ya0Siwk6RixeKZjw07tFpPKzjak/3Mhr8edV54R9OzUbxEwsCTweYzIXXlmt9Iu"
    "8iq287pcXlVxG4RnWr3t1G8RkjsK5Cab3FW6JyGz7WCnfovAMYJAnuUYKtZrLLPhaad+i8B0sOpU"
    "WaaTdG6WUSvnIg35FqrjMsu3pgE83viwc6sFfA82nhC3iOtTppvDZgehEFOnBYQbj/Q5SxllnFuW"
    "UT7t3GgBtgaqxX2Ot6atC5bZsrVzm4ViG48EgyCcY4SM5jjf5LaEcHOXBbgKypE2y7/leTgsI766"
    "uccC1qPDdjlSRMQ7jGI5wDIbQG5usYBCxIEldLYOkfEnlhFxJ3eANx2sdZWthWRkWeyxXu/mBguI"
    "U0jhiD+lO61itGIZDXi+kUJAxMQURfJQbCdIN2OwjATs5vYKiFS4py2ytWW6JSQPMZkC/DX0eWdL"
    "3NRkzTL7525uroAYg7yFEYjIEGPEYxkd2s29FRBj0F0IRFIsIknLQ8zahd6AH/usZJBcIiNmT5sC"
    "KFoAoXZZ2SJtG7NMD4BTs2zBUYx3We0kdcZmEfQsWjC8Y8oShEhQI8tjmZUxNVRgTxp8CQGIelyK"
    "tbnzJ7UCliWcSfSOdLNVuh01UwW5qZkCbyHBTQkiqD2+8yyPMCkV4M6o5mcluTCHmfrJTT0UKAqi"
    "Ap+VBFMrax5BB10SlfOsKplaMfKnTwIFRHHwWaLBPWLF6c5egjC1TwiIFpBvCMKC0ZbOnZQJmGgl"
    "yLk2XnTqaMkiTE0TqDFDlpBZhTk1r7JM2eemlgnUJJCSEp37/CiamPHyAEGWQEkCvk5mtfbYHJQD"
    "8FO3BAoSSEWzgn9qW2WZsnMyAuoRyCNzmw7pZtjs+VOnBMoRuKGb3flIfVZ5hCBI4A4MUsjs/kvq"
    "Nc0jBDkibAN5ipCIeEpxOYSpRyLsRYGFsztRqdOUZYpvP3VIhD43QxBSB3hqv8sjTP0RoSGdIqS0"
    "lnJkDmFujrCB9vHs3iCLgnAeAa2AO5SCnp/yURpL7vy5PQJ3SRlFiC6QEmwWYGqOwLs8PAWIsgFL"
    "F5NFmFojTKB9+Z3i9EyDLMK8JRhutKAIUTJgySBZhKk9AgsVTRFSPog1TRZhbpLAOpM6g0536qdV"
    "lQOYOiWwsKK+oFNUj3J+HiEsCSxn+CbTtpAYUuH8c9cENgxRgBRVE0fIIky9E0AP6bLW0QFiRZZd"
    "1XMDBZJnen7i3MknsgBT9wQcailApM4s+UHu/Kl/AqKSoeenWJI4yhrgk55RFZ8gQt7enobb6Wkn"
    "88NL1MX5gYswqPkBJV9c/FfJuJBteoL14jknWlu7elTYI1RdQAVrKUlRtQDvkjA91lVhbQFWAkFp"
    "KKzxwM2dA9+DL6zA+gKs4q3mFBau3uFdCFyYp1FlAVPzQbslpkROBX/BKockVQG9FAVYA5YdKSx3"
    "wsOywNYIqWu4peGC+YyhuDBXwFVgSXFfQy25gRPW9BQV1jF4AGQtIMrV0Zb8wIvGSoprLJhcMYgo"
    "RtZgXQG2Eb31FNZJyBzwAyx+/jRsaYG1YnRsCapg4UM0QM0EQlEFtOgIHZQihsJCDuXwprWw+Gqw"
    "JT/opXYthZUwiYAMkbVmgaIfDOBHnKIqz6GyhmrICFeDLbnBKFtvKSywDiuBYALrqtrAFWEH31FY"
    "B4sM4pZhwOiehi2YQDHFGkFBPaByhTxUV9xAX/ICLFeyISbQWD9ILWHZaqtqsLIIa5qOwkqGYVZg"
    "rKmZoOQHSijfcgqrIPJAAFeSqaoRTBG2bTWFhRULhAiFGVY1QsEPlFRD21BY671mEoYLGfJp2NJY"
    "gTu0IwX1RgIXkhzKyooJTNEPlFYdiYhwKLAxqNiF9l7VYGUR1nSWwmJPPngdpHJdM0HRD7T2XUth"
    "FZpCeqhbTNUIpgjbdSOFNVAbcQYhzIoqrCvCDv3KttYxqHYhv0FZUIMtsA7It7w3FNYrJYxSyBIq"
    "o7VFT4BY3ROvhUOZtR6FCWAINVhZhDV9T2GFBaLNIDOYWqCxJfoJsH5gFBbWnXPgBpoxX4M1Rdh2"
    "kBRWA7eH0AgcTFVHW/IEa4bBUFgLJaKCUCuNq6GWHAES9uApKqxaDRkX+GLFvVzRD6yVA1ljDp8r"
    "BCkXMqTXpgYri7BgAwortNAGMi7kBl6DVUVYNzIKqziUxBwKQiOqozVF2HYUFFZbbwzTWGnaGqwt"
    "uZftR0VhLVRyQBAkAxPXYIsRwbHRUFhgiRaSsdNCVvzLlyOCAwq6hPWohwjFgSmB49ZgRRFWjw2F"
    "FVI6CAfaa16FLUYEZ8eWwkI0lBJWiXTK12CLucE1Y0dhNZBEA2saaJiuwdoibDf2FBYrUQ98EZZF"
    "DbXkCMqN40BRISSiDgRcp0LDLSs6AgyLwFpUhLhykB2wKaoGW3IE4dU4UlioUhkAa3xuVg225Ajc"
    "mzWshMoR3sfWVVuDLRJx79ewWgnOmRNaMVeDLdUig2/XtgXyaWDE1sOs1WBL0kTvhzWsMxAVITUo"
    "Ziuj5aWStGHEaS2/BIoEsN5hjqyAFkvSppFkicGhMIcCojhzUldhSwW0azQJCHAokHu0K2D7Gmqp"
    "JLWNI9ELD4XwhX4LsVHXYEtuoJuWxFo41DjjUO0AslRDLXmBbPrRUlSnkXl5z2WlIrWl6eLNOC6r"
    "JisuGUd5iin02wpoyQvE2AqSG+FQbgOd897b2lhLvEMMrSKZHA/FtRyURlYdbcENRNdawjvwULx+"
    "HkKtq8EW3EA0rScsCQ41kN2d48JpJ2uwBf4pXNsRToeHSm64Rg2wlsVsybS2HQj/BFQoc7kSImzo"
    "VUCLjqA7NhCnlZdcO8s5sGXuq7Cl0cpODorCSiHwuUoALGuoJT8QnR4ERYX0BSQRimhnTA22wDoE"
    "64ApUlgI3cILKZiogRa8gI+dJ6UYHorCHxcKki6veEEhzPKha0ndCKge+KwDz1KqIkxYVeIcvOv6"
    "ngREOFRC2NJY5XFRgy14AW971msKKxlUdmACyZWt2aDkB7zpRS8oLnANhjwGBbAarCnCqp5RWCgV"
    "tHRAa5WQNdiSJ/hedz2FtV4BAYdixOpKbiyZwPW2aygolAnaQziEVF6xbFGpBFjfEUfQ2GMKwQvG"
    "y2QVVhZh205TWOGwCw8KUtTua7iqiNt3guICLYdsA4HxA2BNEXboGIXF+6oVVNAeEnoNtuQIbmBt"
    "T2Gt1ZIDB3feiRqsL/nXINqWwgI/cBJYOFClSkwoipUAK1uScOBQJqTR4eY4UYMtuUIzqNZQWIze"
    "Hv5AZluDLXlCN5hWUVgseUxIY6IKW/KEfrCtoLCwxjy2BMK/qgZbTA6Db0YKa7XB3jvHtK8t36Ja"
    "KdjQkB0BPFQwpvCGbKhFnoYtqpUCeF1Dgo29hGIBlgTEMFcL47bMPYaObIvgoQoFBMuAMfIarCox"
    "pWFoFIVF+dMAUYACx9RgSyyhGcaGU1htFToXt85VR1siod3I/EBhLfxhOPzphKjBljxhHLlvKaxn"
    "wD9c6MOrBIWiXinFCM6/hHWXzCgHlFFhtVuDLVU5epReUVghnIQVzBju8Ndwi1XpqMiWJhwqoYDm"
    "wMSZrZWlRcFSdqN2A4XVGqItWBcF4Rpscad0NK6hsJY7bzDiqCpqSaaSI/ZyEFRscsEoBl5RMW1R"
    "BB0hdy9BPf7KB2Y4ate8ssbKamUDsIzCCmAzkB41BEZegy2JVMPobU9hgTlzfBQ2lCTV0RY4mBZj"
    "YxsKixtEUOkaY2tLt6hWag2whsJaxiAgeuzirsIWpkz7sSXtGHCoM2AGYDRQoT+dIXFSsqD92Jll"
    "InOh9UoY5KCyso/limKlgerJdBQWPMt6qBq8qaxbVxQrjR574yksZARpBDPY2VeDLfiB8QBrKKzG"
    "nODBu7zSNdiCH5h+HIygsAZbESA1OFGbrxL1sMA99GrGnFJeQekkTKUsdYW0YDWAkvnilxC4Nd6e"
    "BgeaCmjJDawHWE9huQ332DLjKttYcGyBgkKxP2pDYaXUYQuLi8oOtCuKlY4BrKSwynvmUa/UlXXr"
    "imKlUwDLKSyO1OBtFLomgsLBBUdwbhzVQHEdGACYOBQjlX0sV5gx1wJoS0G985ARoOrnlQ1oV5Qr"
    "YaiQyJew4pJrKRQ+zVSzCj9wRb3SA01SluJKDotMYA9jFbXgCN6Mg1IUVTkGY5VW2PpgC6zDw2pQ"
    "gsJi75/BDpqKRuOKaqXvAJVRVGybgGoBYk1t6ZbsOo69HCmoB1JvUPuqdU04WWKfDQfYZR7HQ8Gx"
    "8IYPbSsNT64oVjZq7GRHYQV2VEJBxpipjrbgBo0F2IbCYj2qpDZKVfafXVGtbCCPS09hjcAeWHyY"
    "hqrCFvyg6QDWUVhIYUZCHnfGVnJjIeE249hIS0G9xu5P7SWr7GG5olzZ8tFLEsDhULy5CG8+lao2"
    "1pIftGp0a1gB5RJYF+hcFbVgg9aOVmqKqmDFAq8HQ1SaJlxRrGz9aNawBptVgXpqX0UteEELlY1U"
    "FBXqJOy3l0zUYQvcsx1GtYaFtKiw+Q0lpadhi2plx0dJYfUlBBkPEYYpbUUNtuAHnRz5GlYYKG/A"
    "ss5XNp9dUawEoszWsAoIoockKWt98a4oVnZuGNewGupQg53m3FVhC57QtUO/hsXi1uGerq40m7ui"
    "WNn1Q7eGxUZgSLqKu8o2liuKlT0bGgprwq+aw9Z4pDQ12ALv6MXg6SKDQ4HHcOGAhcuKwOyKamWv"
    "BrvGVUyDMzjwXFOFLbhCbwe9htXGWaiYIDlUdqDh2AID7f2gaFyEQ6UQuM58rTneFcXKvh3EGhbr"
    "fHzCFtR6FdiiWNn3A6M5x14yvLfbQyZTNZ5UFCv7sR/XsAJ76aA0t7ayB+2KYuXA+34NC4ZQCh/P"
    "xWqrtyhWDrJfZXOLD4BkHHiNYELVYAueMOjer2EthxKaMbz7oqJbu6JaOdjeUk5jL521wL2Yh9K8"
    "MtxCBBt8rymou2SwyvBmSF2jX0Wpcmh7uUYVDIpyyYyqdU64olI5dD2nZNHhE/0NtnEDVTI12AIH"
    "HYZuXMPibZQQwiyQpepoS34wdv0aFqbJAq8BwlRbukWpcuRdu4bFRgyOm8W+spPlSqCi8xTUXzIB"
    "5R2DhSAqvQiuKFWOqrNrWEhgMGfAFrWrVXm+RD5G3ek1Lm7CeyU586I63IIjjKaTa1gNJYMJO+aV"
    "jSxX1CpH2/E1LPJPz4SrbBHCkYWFO7p2oEvM46MbNLgsViNPW9YXlMrRtx0B9eHmVqZUuNevgln0"
    "gqZt1qjAwIEbgNO6yhYWHFtygrZ1JM7ioVgwQZgFUmNqsLoIa0iy8fg8Kgm8FtatqmxA+6JQOcKq"
    "JYnc433l2D0U2nZtbcKKftC1fI0b9m0k3oGin065vkAPxr4ZCEfy4X5i4aFiwGfLVUAvy7CU1+Kh"
    "yuLVM3wAdA225AhDA3UShZUcNY+wC69qsLoICwSOwkL0BjIHcbbWNwHHmiIsRCkKa6DWg6QrFasO"
    "1hVRgWpTVLzdFV3AyZp3lRbu4AcxUlCPD0NQQU2rLFxRdIPBt2KpUOGhAm8ihXrM6Cps0Q28Fx2F"
    "FXjPGIPCydeilyi7gTeipbDYVcmtAVZX2cDyouwGXoqGwuIjGiAcYG6sjrboB5BVPIW1TgqIEbga"
    "XA22xA961wtLYcELLBBw72s9E16WA4JrBAlecChnwlgL8cBU+IEvipVj58CKFBcqfeuhwHOGVYer"
    "irDY4UZgUfSBfAGZXFVHW3KF1nEhKKxheIcTbmG5GmrJE1o7CE5RIRhCYQ7xQFR2n+HYkic0tuUj"
    "hfXAZ1Fgxo6yp2GLauXoIQ0sN1rgUAaAgSBAzNU1XFnE1bynuHAAlDgOCGhlG8sX9coR/It3FBal"
    "GWO9YLxy274v6pWjNSNvKCw+dN5D0aTg/6oVSuTDmI57imshiEHe8cjtarAlX9DGc0dhPcwa/I93"
    "4lSWWVGxHPF+UhJs9CWzkHAccFFe2YGGY0vZDNYp1xRWSCOgztVgXV2DLbmCMCjSE1jpvcMtHCtd"
    "FbbkClxDsUthtUE5GGxgBavillyB6ZYLimsF3tiBkbGyleWLkuUwamTyBBZv0cTme9yKfhq2KFkO"
    "Pd48uoQ1lwz/DJ22sgpb0iegfGQjhYVyH+IMBBtTuf3VFxXLodWMDRQW7yLkDggIY9XRlvSJRg2s"
    "p7Aab5PXQkgpq6Mt6RNOtayjsJZhuOVKispmljdlmUr5Nayz+EAPDmS8sp3li5qasoyQMIvPT+LG"
    "CQ0lVEVT80XBcgAzsobiYgcRVNDM1FrqfFmwFEquYSHSCKDNAv6qwpYcgeN9UhRWC209Fw6WLq/B"
    "lqTrUY7MUVjjPO6LSMjqtgZbkq572a9hnRZOoVYhKhvRvsBq+k62jOQGd8nQucDgnld2s3xRsOwb"
    "KHFXsNx6rzhKtpXdLF+8xbzHZ+4YCiuVVLiPgw/MqsEW/KDHMa1gNTJxWCUQxmpuW1QseyVxu4bg"
    "4i+yNwqfb1a1bWnKYK7XqA5veOMK6sjKbpYvORcT4xrUY3xxEIJrsauoV3aD6BnJ5f6SQ6kHpRPk"
    "oco2tC/KlV0n2jWsxCZuKPZg3qqwBTfoGtGsYfG33qnwDPrKTpYvypUdFB1MUliDT4VHldlWdrJ8"
    "UbDsNBClFazDkQKrcezplasYK+1CC70G9diRATPm2NN37gNoec9cSLYgSeFQ3IYGZxCV3gk8ttQ7"
    "AQXZGhYWHHBofO6wq45Wl/oRBFvDKgPEXuMDY3h1tMXmCT6sYU0QWIF9eV2FLXVPWN6vYS2qSsCR"
    "0Buehi01uyjeMk5BPdTQxgEbMRXDFvXKVvCGosKhArfw8KmoT69bPLbUSjVyt4YVgSJZgb/ZoAZb"
    "aqXquF3DKkwL3Fp8AnkNtthKhR3gFBZoHP4qCVh8ld54PLjUSwXhb41r4R/8fQkw5upwfalPLdxG"
    "TmAxjXPlwBt0xRVEuauOCwoLhzKF/RiQH54WafDYUg/gwNkaFooxaYKY8vQWNB5b4J++ZeMaFh/q"
    "AqvWeFdbuuXmSseGNSwsBvzFts5XTVDqrdSsX4NiC5HHrREudQ3Wl7pWWbuG9UC9wQjeqae3oKFi"
    "LfmBG9gqJMjLIClC7Qxp09Rgiy3BzNOgCIdC5OLKW2GffpwcHqtK7cvMrWHDWhBMQKknarAFPwCO"
    "Zdew2kIK8wxb76ujLTVxcyjqV7BWhUc+S21rS7f4fEkLJGnJEcKhEkaKzx6Rj7aH8Pmz3ww3w13/"
    "djidtnc3x2f3h2Hc/vzFxcWz48M4/9RvD0OHj7D94gK4ycNxeL2/g6Mf9g/H6ewvLsBNbrd329uH"
    "22+mUV482x+2w92pmc6D8d42Py8/Xz0k9+7hdjhsu6/3h9vm9GwLkG1z3Harw+DA6WG68yN33zT3"
    "j45Ix9w1t3BMP3Tb22Z3fRzum0Nz2h/Oz+vd3oGZtv36eb1FhGO0q0kQp/rph/3DXQ/GvcZzIgb7"
    "KIzju/1P1/e7hzSGEQY0nDHa/X73gSCndzBtzV2/tMcMeTo8fBLiodnu8Pp+GQ77zxpgbmyVuco9"
    "XRnfJf5EH7382OvT54sHMx/fNf1wOH+Epx1Pw2H57vm9A0ANh/hue9jevDvdDcdjB+sED3l209ze"
    "NmGVpA+DC5yPwBfztV29exiOzenhEJbOtLS3vwz/dhgGWEhcuIv43rd3M8j08vuhX8YDeOftCcZ2"
    "c3oH52FZkWDDeWDU4XB6jcdOo7k5NO+PXbMb3uz7gUB/GaaUp7uMrs6XfgRT7YYDLu9vAS68BJt+"
    "caHSocP53ben5mZ4lV5/vd0BCNhxdcQf0Lj32/vpp3YHBsYhvWJXL9KLP1y9+NfNFibv/wJcKWQH")
BUILTIN_HILLSHADE_QML = (
    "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")
BUILTIN_CONTOUR_QML = (
    "eNrtXVl32ziyfu9fwdE5d/pFtEjt6lZ8TmI73Z6xY1/b6UyedEAClDChSIWLl0z6v9/CQhKkSIm0"
    "5NxkWllsEkuhUCgAHwoFcPq306uTu4/XZ9rnOQ216/dvLs5PtJ8XUbT6pdNZBrZ9ZPvLDos8whH+"
    "Wfv59uPt3dnlz8c/TXmOBQpvbeSSNygk+A8aUou6NHp666L5q5bR0pbokcfzl5AuVy51nl67cz+g"
    "0WLJQ+9JEFLfe9XqHfX7R+ZAv/VdP1rEgZflOA3QA/Xmv1MvCl+1zJYWEISvPPeJU0Bx5N8QJyDh"
    "4tLHUNYpDZHlEpyLuqPLPBuXKW9mFnjhQ5AIeVpawMn8CfKTgHg2kal1iFxSL8lryD9r3N75gpCL"
    "LOKGZx5nSZCOnlxygiLC5ECgRhfoiQQnvufQeRygCMTx9TYp/usFyw/0vl6i1R1dhV9fR1FArTgi"
    "d4zk1xviYRKwBCdxGPnL68BfkSACwl/vyHLlB8j9euaSe0H3nR+RsHX8k6ZNHWilkD3B8zkmXkQd"
    "yigem9NO7l0kuSFL/z6Jz15E5C1Bgb1IYpU3EX0dUCifHBvTTvLIOOikLEwjyaq25E0I4iSJxODZ"
    "pUsaXSYxYYSC6C0lLkS2NIc+Enwq5cbjsXx579HoVQvaihHDaQZ4PntcgU4IvcvSyxRnF2d/gOrY"
    "dryMXWA1KzOXTVaNF3+DvLmsKwTxtMfTjvidhEKxEMZ+ioydfM5pJxEBfyNJi2nhwn+4RMEnEgid"
    "OPdu48BBNrmGfhIKUT1GQczYOlNkZrtouQK1eNW6I0GAmBRSnQaVox5paV98xwlJxNNDzVbEjrgu"
    "ipK4sn4J004SPa3g4dzD9J7iGLlvCYpiyNbSLAqBrKgTUJvAp1jhSTDDVRO6BAkQdCWFTykNjCKk"
    "Y+IAW1hfpSqcSu9qxYUhWICe0EpisjgPsR7OfsKogtyYsLYVGf73NmI9pNWpypWVWJ2GkUop277r"
    "grQgtrKMaUdkT9p7YxWnEOBQl7B2EdLP1Im/ashdLRBvB9ulq1nkz0DEIG4e5PiBTWbBIuDSFvwm"
    "jLm8qZ0AAmcB12cT0tBwhjy6hHelGdKmmEk+Z+tNsa05nt8kdZtl96ZZb56siTZWfeqy7sH6Vghd"
    "75aN+ER0Jde3P8met+KR6hAGLUTh138cazK0sY31Mek6en+AHR2ZfUfH42HXmIzQEBvdP1vPlzRy"
    "6dybYRQuZisURYRNolIqRiPB22jFZ6k0e/g5RgFpRoP3ecZMSmXwa/eZJGZLtJrFMKDP+HiUUuw9"
    "/mK007/PJc4IpyQvLxuRUaU9E+PpM4VeQukFql1Wyk71B7gzo15IMZmtfPdp7j9X6f7tA5mc1lnk"
    "nriNaLDBbgYjgB+kRMxBt212B21z3Gt3B4N2MLd+MY4Gk6ExGvfbxlF/YpiToQlPI3M07I/Mttm8"
    "yEJv8V02BzYl8kBxlHUW42j4TBI7tedOKvxiWrsHRWUpZjDHguI/s3aQZDnDFHAdYJgZQLl90XkB"
    "ga2XsYvs8tQ4sN1L3TmlF6+9KGWn+j8Q9GmWHzo9GGcCD5avz5REHMJIxeegWW6SbEZFdPjdJbgO"
    "h+pBwe0QZRc4WB8Q7gMSVkihBizscFyYIf9QgfDTTgW2TzD/W+q6e8b8QNY9YP6Xw/xvuXxrYf6e"
    "0ccOmUx0q9+z9b456QL673X10aA76eN+D412w/yWH2ASzPY1Dqyh5G+KpfYBAYsApv3fA2H8OCoD"
    "uMakPZ60zZ6ptEm/O+oPWEP0RJvA08DsjVgC81ll7opwEzpFkNt9PpWdZNm0PocJ8sUnyOJEmEyQ"
    "qvlzb1PkkhM9TJIvN0leSgnXmiaHXRN3h9ZEH04sU++Pe4ZuIXOkD00HI3viDFC/t5NpzJsr3b2x"
    "NWy2uznsm06kCz+gX3wvQi5osw1vsxVMrdlg+e2n5ZyyY4qWvocP8/phXi+b11+gkfaHGxhLsyWJ"
    "Fj7O6TPhhqUmlOgXpW6Ns76AlDjZXYRzz+YF+3mDzgFgvTjAKgKpaSfdZ+avAfclIIF+35UzNF9c"
    "WsLRQpB02cgvJnEOrwIUguIrU+pN7JIbSYhtK0v3iTB1n5BMBZAu1D4RIP4fyxzbmKCxDoMagdkf"
    "Ix3ZY6ybg17XGQ3J2BqQbPbnWSU7ghFu1WVb97dnLUmya4+GDhqaOhkYfb1vmaaO0GSs24SQHuAL"
    "RBzrT+meAaqpO5GydZsrwMwK0P7+OfajX5mLgHjS/kcbaK80IymV2F0LG7inD/qDod4nFtbHaDTW"
    "DQvhruWY9og4WakDpdRphwtEvoiyw53RrnHYBf7udoG7Y2tsDEY9vTecdPV+f2zoE4x6oJk9MjEh"
    "bDI57AIfdoEPu8D73AUWQkpxNH/7XvZ5e4d93sM+72Gf97DPe9jn/YFXWTugdPOA0r87lI4niJCh"
    "OdSN8RiWpEYf1o89y9SHJgF87vTNbt85oPQDSj+g9L8ISh8NDjD9ANMPMP0A0w8w/YfeDMnZ1v/i"
    "J8+mHWXPhweERJKXRzFPiYNiN0p2bdLoEzZxa9QDtiiHzZ1iisM5tv/WtdG4axHTwabes/FE73ct"
    "R59YeKB3x4ORhSZmf2L1Dmujw9rosDba49qoN2iLf5kzEHf86U/aZU/fy7KpezjFdlg2HZZNh2XT"
    "Ydn0gy+b1nG9EshfXXlXjWSPOTTpFrsbqMznqzvuDQjBjm6NBljv9+EHmgwMfdLtGrjXN3HPsoo+"
    "XzLnaIQRYEwdDce23p8QpFs9yGmPJqYzGDtduzv+c6vTFrsphoR2QFfi5piBE2n8sh11EQHDdQQV"
    "CjXQSNePozteMX7VD8kD3AiWMTqfQWEV40WsZT4RyCE95bzogx/g2xWy+UUp7E4UtKIRIN0v2c01"
    "DruB5h1veXELzSog95Q8vPk0DzBfcL1qsdlf+S/XTPickbJFvwNOrgIKaypJOXMGb2lLWMtRNsn+"
    "Tuh8IVZd0IdvYyuMaBSzDAL0u2QO461QsFet10hU4pZ+IeJenWvh2slrJkmNBuJd4QXWDR5Ob+5h"
    "nKXVYI7vyf9BRh26HitA3q9U7Pss1Xu2YGVVyGrLxBo9ySWkF/0ThjbOtnx/i5aU3RZ1eavdLojr"
    "aqfuXAMIz9r04fdoKbwIaahe8GNkLL1qDY8GYjkKAnlifL3xXZyInj2n6S8IG1iVdi50TYexAt2u"
    "2GW5+lix48CyTPx6kxOdCBPcsIMC+T9jNQETXygmBxH4D2gqybfZTZPKhkhN7iqJzY0g0rF7rriE"
    "xavaBiLknc8O9CimgXxllyj8pLEfslIt/lLklYWJTicTQBPw8YdfVBSysTehsZlplkq9HynJpUiL"
    "BSnVKHJtIRv6oR97WAsXaEVY7o/CM5a95tuLBwkRpQm4M+0HNtVtZjWlXiPZFYeUokuyOvBARYjD"
    "vkIvFSQPuUGYUqUCgtTHQoICaR5Wgy+lsgUKoph/KcX4YqDKc8f4VRIxVaoaAQVZRf8yTkuKyRdR"
    "YK7Awx+/Qbl8gi9Wqii22iKRlQDlbif/WSXWcMCauaxg6ZIIYam4dJea1Aqn3XIGtoIxrchDXexU"
    "F0FV46g8nElhVacOhU1oqhpTlZeoQKxSWmXIqja+KhjfFEubamArPUKXmOL2J3d5Hq5cDEY9SSrn"
    "4srpSGtbPWLC2FFOqNudtM1xtz3o885Si2DlEbjyIsx6VBXjTjkdYevp7Kr7Ng1st6boEmNHRWO2"
    "jSZk1lZh5VQLI1yTAsQStpwsDMT1SOVPzFXwqFjMmpHdrNXcMNaInjSK7dTbNh+R22MrlRyV262x"
    "8kfmymmlJ+jqUeRH5yrGivokXlCKylG63YRXcaSu0SBWPW2JQ/Yr7VN2QrpSIdOU6nnozYN8lkWa"
    "susN5Wm26mPM1XVN8qpm+I3DcppD2nQ2D75p6tTEvGGILSRet3DVU64iGWkErFaiLEPhZHGdQXEt"
    "s9LW1UPfWq5kI2C7Pm05/NtURmVHfWuIqnCwd9uQlOUTx3grB55cwp1rpx7RrVGpqgO51d2nAeKv"
    "jz33gfqb4/59Iv8tg2gD9J+3smbBeV/yputAJ707ZcMqUF4LdlgD/khrQHHX2P5XgBsvDtsfENq8"
    "riuYcr75EuywdKoAkgXz1P5WT57//7102suS5pkLxFpIfPOVfg0Bg4K863S2HeDzDwqIa6n6Bkxc"
    "pdB7A8QNIGwtoH5AeN8Rwpt2sm2lQky4QNh/0MQvtpsRh7ndCghV9pyGSVjJjhCEru/2qal/c30r"
    "+fCNErx1UyNN+ZoZDyB/LyUsGIagozSIb9wmGydpktcM2aZf81FjahWfbPsYR8PCpmhBIqc0jJQa"
    "Zh/wSUKS3brivh/e1Nx1+sduPaNJn9hPbyjvB9ADNrjPhKoDQcEnJ3ONWPeYgMUILGW0hwCtThYo"
    "YFttcUgu0SNzR74g3jxavPWD13Hkf4AkiZM4ZHkXLy2+Acw+AYXxKQ1U7xThwOwim5RFIElO0Jfu"
    "Dk60lvTvbvQru8KIfaSqlFDqTfGaeSzLQuMwTF4C5hixlvGYeZ7YsIRj9yj1Ch5MnOklrNs0Tpcv"
    "209gQbdK/EbSBMzioPnAWxB7p9JLLOv2AVkRFCXhm7sS5l3DkA4Rp2QeICyXJXPiL0kUPP1GPAKL"
    "RJ+3UMbZHbQh9wQR3/4hwZXDgorFK5vsawTFlisn8puMg0oKD9zrpK7sk2Ihr/BafnVTvyCN7bXe"
    "nEKpZ7IvzEpw0ep35GGXt8g1Uw8vuhLhLe3pKvumEveHqjOUrgLKvokGwxgMlrb8iNI5d0aWH2dS"
    "pSm+cgUvilhXBUlNWtrnGOGEmf6abIQPkizqw8KXX2kTgCqrbjqZyHIykVyTwOZaaLARPpC760IB"
    "+XTA9Iiwz0MxpxoS3Cs78PxKrejcuxbNnI7+S/R4EkNKzMYCTuTcY8CViRKmVMEWGxkyTUkKljNQ"
    "KZEr5oalMzKPSusAW3I6v/ZDymhcBXyCurtp312039y031y0b9oX7btbeLy9KXTUIPnwmmhmEMc1"
    "CqKEAxieuDMZU1r+eTgfxkdkw3Ie2bwXsYmIKQMMdWLi4y9UjBuxx9tT+aaeaA1JI20e5rSeFMMc"
    "uVZMY2Aq85JA6ZUEdK/pI3GFq01PllagvqSe/KRX6pGTFJh6UgG3CiFTfPmO+z2xT7QpURD85RwE"
    "9Jh9wE0RCSuNBHN+5iRcs0VumnGf56dZd7bdzU+z6Uxb4adZeVpJ+iDKckqcEJuLR5iFrzftKcFQ"
    "TGa+M6Mesm3mHSdUZptIUs+/hK56E6SxLTfG2XcMW38BcFV2GuXOf+26bExJJWD5zLwrC3EAPpBt"
    "cpRWxQb2k8JxDNZhX9dREohk3uTM5swms62E049hVJFk4Ctn/BbOu6b04VXN4CLIkDG8APEs8svw"
    "glk8T47zIJ4ZazI0M5Xni1CM5pKMjDlmXFetFFmc2j9FFlBrJa8qJBHMHteZlNKSEUJk4kX87FRQ"
    "y9jZnI4V1aTUTOVVuomu8+dNYsmZw/OyTgzj+fYSJnLxkp1flJGrLM5Yl20D2a8fRGwiE2OziJPD"
    "iU1Iis32LXTTA4FNKA9+7dYlW7DaNSklD3xrF8gKa1LM5eVm0iWHB/fYsNsPQL6UyKoORe5VdusH"
    "Jfcou9Ts3IQmt05vppsZfZsQHhpt8a87GNSg37w7MzNtDcLcENxIyke9umT3riB770/ftAu9UK9R"
    "zm3uUTJr5yNfkvY3aoDyM5/7bIuSc5UvJreys6HfRnLZedG9ym7TGdI9SrFwrnSPlMu2VffTIira"
    "lVtyW2DkfRnLuawFkHhfiQPzuYoQ8L4c5VVkKpfO/VYBVJFTlPC+VM9yGavB2XZx1YZeDSuzBVjV"
    "qVUlbNpeqyIouq/CPblca5DnfguqWc9dqnpFzLKeTYUr9+WIpCJTQ6E21I49KsSzdGAdBGznuWqK"
    "f0bOvVR84/RcQwbVk2/TGm2YWneq09rEWadWNabF7fUrn/S259swpW2XxMFa1dhaJR08+KN06thm"
    "71xST+w2J+ZO7MdW7ot0dQmoO4nPdTGsIP2+oWdcmY/i28BfCoPxc2tapLP/ChdL2Fe9xfURO1eb"
    "k3nJWvMCmlW6fK9K7kipd4gkN2Zk14iwmzvWvnHEnKTEZSH8TYx6xX2v6t2swm5JjFx2T0ZH3peR"
    "3eOQbp1cwOhecnVjstfAR4HzU/G75sWKa3stS4tgTPAHiuckCju2H3t1LhgqnPdCAWUGb3YNSLgt"
    "0R+Mdph9QipjD9qmRKTTdFfu2Jh2shcW5Yi93zdqirWwnxLXdel3dWxKb7fknSWACTCgVhyRiPFo"
    "+55D51roB5F6v0aLh8gdd+Z6wodjITt5dwEG3k/9By+5PQZG7XjpZZol3rUHcR5fN1vagkIDeMqx"
    "CHGNSnL6gbiKT2Sd7OfvTs/+tUP+9+/O7253yH/38fqsefb0vIeQqaIfigSnnbJmEp3R9zD3h0Au"
    "XwAkvTHwH8R7Qo+zpASxAkqyTkERma9F1itF6rXeetw6P21N13sxTw3w5o6u1HMSx9OOCMzUMvEL"
    "YR4SqW7mAn+adj7PKfD1fyV9Q7A=")


def builtin_qml(blob):
    import base64
    import zlib
    return zlib.decompress(base64.b64decode(blob)).decode("utf-8")


QML_ATTR_KEYS = r"(?:attr|field|fieldName|classAttribute|expressionField)"


def remap_qml_fields(text, layer_fields, elev_field="ELEV"):
    """Point elevation fields a style refers to (e.g. ELEVATION, Contour) at
    our ELEV field when the layer doesn't have them. Returns (text, {old: new})."""
    refs = set(re.findall(QML_ATTR_KEYS + r'="([A-Za-z_][A-Za-z0-9_]*)"', text))
    refs |= set(re.findall(r'&quot;([A-Za-z_][A-Za-z0-9_]*)&quot;', text))
    have = {f.lower() for f in layer_fields}
    mapping = {n: elev_field for n in refs if n.lower() not in have
               and re.search(r"elev|contour|^z$|height", n, re.I)}
    for old, new in mapping.items():
        o = re.escape(old)
        text = re.sub(rf'({QML_ATTR_KEYS}="){o}"', rf'\g<1>{new}"', text)
        text = text.replace(f"&quot;{old}&quot;", f"&quot;{new}&quot;")
        # bare field names inside expressions, e.g. expression="ELEVATION % 5 = 0"
        text = re.sub(rf'(expression="[^"]*?)(?<![A-Za-z0-9_&;]){o}(?![A-Za-z0-9_&])',
                      rf'\g<1>{new}', text)
    return text, mapping


class StyleFromQml(QgsProcessingLayerPostProcessorInterface):
    """Applies a .qml style to an output layer as it is added to the map."""

    def __init__(self, qml, builtin, stretch_raster=False):
        super().__init__()
        self.qml, self.builtin, self.stretch = qml, builtin, stretch_raster

    def postProcessLayer(self, layer, context, feedback):
        if self.qml and os.path.exists(self.qml):
            with open(self.qml, encoding="utf-8") as f:
                text = f.read()
        else:
            if self.qml:
                feedback.reportError(f"Style file not found, built-in style used: {self.qml}")
            text = builtin_qml(self.builtin)
        if layer.type() == layer.VectorLayer:
            text, mapping = remap_qml_fields(text, layer.fields().names())
            for old, new in mapping.items():
                feedback.pushInfo(f"Style field '{old}' mapped to '{new}' for {layer.name()}")
        doc = QDomDocument()
        doc.setContent(text)
        ok, msg = layer.importNamedStyle(doc)
        if not ok:
            feedback.reportError(f"Could not apply {self.qml}: {msg}")
            return
        if self.stretch:
            # stretch the style's colour ramp to this DEM's elevation range
            r = layer.renderer()
            if isinstance(r, QgsSingleBandPseudoColorRenderer) and r.shader():
                prov = layer.dataProvider()
                mmo = r.minMaxOrigin()
                if mmo.limits() == mmo.CumulativeCut:
                    # honour the style's cumulative cut (e.g. 2%-98%)
                    lo, hi = prov.cumulativeCut(1, mmo.cumulativeCutLower(),
                                                mmo.cumulativeCutUpper())
                else:
                    st = prov.bandStatistics(1, QgsRasterBandStats.Min |
                                             QgsRasterBandStats.Max)
                    lo, hi = st.minimumValue, st.maximumValue
                r.setClassificationMin(lo)
                r.setClassificationMax(hi)
                fn = r.shader().rasterShaderFunction()
                items = fn.colorRampItemList()
                if len(items) > 1:
                    v0, v1 = items[0].value, items[-1].value
                    span = (v1 - v0) or 1.0
                    for it in items:
                        it.value = lo + (it.value - v0) / span * (hi - lo)
                        it.label = f"{it.value:.1f}"
                    fn.setColorRampItemList(items)
                    fn.setMinimumValue(lo)
                    fn.setMaximumValue(hi)
        layer.triggerRepaint()


# post-processors must outlive processAlgorithm
_POST_PROCESSORS = []


class DrcogDemAlgorithm(QgsProcessingAlgorithm):
    AOI, DATASET, BUFFER, INTERVAL, INDEX_EVERY, CLIP, CACHE = (
        "AOI", "DATASET", "BUFFER", "INTERVAL", "INDEX_EVERY", "CLIP", "CACHE")
    KIND, SMOOTH, MIN_LOOP, OUT_FOLDER, PREFIX = (
        "CONTOUR_TYPE", "SMOOTHING", "MIN_LOOP", "OUTPUT_FOLDER", "PREFIX")
    DEM_STYLE, CONTOUR_STYLE = "DEM_STYLE", "CONTOUR_STYLE"
    HILLSHADE_STYLE = "HILLSHADE_STYLE"
    AERIAL, AERIAL_YEAR, AERIAL_RESOLUTION = "AERIAL", "AERIAL_YEAR", "AERIAL_RESOLUTION"
    KINDS = ["Raw", "Smoothed", "Both"]

    def tr(self, s):
        return QCoreApplication.translate("DrcogDem", s)

    def createInstance(self):
        return DrcogDemAlgorithm()

    def name(self):
        return "drcogdemcontours"

    def displayName(self):
        return self.tr("DRCOG Elevation (DEM + Contours) + Aerial")

    def group(self):
        return self.tr("DRCOG")

    def groupId(self):
        return "drcog"

    def shortHelpString(self):
        return self.tr(
            "Downloads the DRCOG 2020 lidar DEM tiles covering the AOI polygon(s) "
            "from DRCOG's lidar archive (lidararchive.s3.amazonaws.com), mosaics "
            "them on the native grid (2 ft for QL2) in NAD83(2011) state plane "
            "feet, clips to the AOI plus buffer, and writes contours.\n\n"
            "Buffer is in feet. Elevations and contours are NAVD88 US survey feet. "
            "INDEX = 1 marks every Nth contour.\n\n"
            "Contour type: Raw traces the DEM as is. Smoothed blurs the DEM first "
            "(smoothing strength = Gaussian sigma in ft; the default 4 ft best "
            "matches DRCOG's published smoothed contours; larger is smoother), "
            "drops closed loops shorter than the minimum loop length, and rounds "
            "the lines, similar to DRCOG's published smoothed contours. Both "
            "writes two shapefiles.\n\n"
            "Outputs go in the output folder: {prefix}_ft.tif (the RAW, unsmoothed "
            "DEM, flagged as raw in its metadata and a README), "
            "{prefix}_1ftcontours.shp and {prefix}_1ftcontours_smooth.shp (the "
            "number follows the contour interval).\n\n"
            "Aerial (optional): {prefix}_aerial{year}.tif, DRCOG's aerial "
            "photography (DRAPP) over the AOI + buffer rectangle. Latest available "
            "uses the newest public year that covers the AOI. 3 in where "
            "DRCOG flew 3 in (6 in or 1 ft at the edges of the region). Only the "
            "needed part of each tile is downloaded, but expect a minute or more "
            "for a site of a few hundred acres.\n\n"
            "Tiles are cached in the tile cache folder and reused on later runs.")

    def initAlgorithm(self, config=None):
        self.addParameter(QgsProcessingParameterFeatureSource(
            self.AOI, self.tr("Area of interest"),
            [QgsProcessing.TypeVectorPolygon]))
        self.addParameter(QgsProcessingParameterNumber(
            self.BUFFER, self.tr("Buffer around AOI (ft, 0 = clip exactly)"),
            QgsProcessingParameterNumber.Double, 0.0, minValue=0.0))
        self.addParameter(QgsProcessingParameterNumber(
            self.INTERVAL, self.tr("Contour interval (ft)"),
            QgsProcessingParameterNumber.Double, 1.0, minValue=0.01))
        self.addParameter(QgsProcessingParameterNumber(
            self.INDEX_EVERY, self.tr("Index contour every Nth line"),
            QgsProcessingParameterNumber.Integer, 5, minValue=1))
        self.addParameter(QgsProcessingParameterEnum(
            self.KIND, self.tr("Contour type"), self.KINDS, defaultValue=2))
        self.addParameter(QgsProcessingParameterNumber(
            self.SMOOTH, self.tr("Smoothing strength (ft, smoothed contours)"),
            QgsProcessingParameterNumber.Double, 4.0, minValue=0.5))
        self.addParameter(QgsProcessingParameterNumber(
            self.MIN_LOOP, self.tr("Drop closed loops shorter than (ft, smoothed contours)"),
            QgsProcessingParameterNumber.Double, 70.0, minValue=0.0))
        self.addParameter(QgsProcessingParameterBoolean(
            self.AERIAL, self.tr("Also download DRCOG aerial imagery (AOI + buffer extent)"),
            False))
        self.addParameter(QgsProcessingParameterEnum(
            self.AERIAL_YEAR, self.tr("Aerial year"), AERIAL_YEAR_CHOICES, defaultValue=0))
        self.addParameter(QgsProcessingParameterEnum(
            self.AERIAL_RESOLUTION, self.tr("Aerial resolution"),
            [r[0] for r in AERIAL_RES], defaultValue=0))
        self.addParameter(QgsProcessingParameterEnum(
            self.DATASET, self.tr("DRCOG dataset"), [d[0] for d in DATASETS],
            defaultValue=0))
        self.addParameter(QgsProcessingParameterBoolean(
            self.CLIP, self.tr("Clip to AOI shape (off = rectangular extent)"), True))
        self.addParameter(QgsProcessingParameterFile(
            self.CACHE, self.tr("Tile cache folder"),
            behavior=QgsProcessingParameterFile.Folder,
            defaultValue=DEFAULT_CACHE, optional=True))
        self.addParameter(QgsProcessingParameterFile(
            self.DEM_STYLE, self.tr("DEM style (.qml, blank = built-in)"),
            extension="qml", optional=True))
        self.addParameter(QgsProcessingParameterFile(
            self.CONTOUR_STYLE, self.tr("Contour style (.qml, blank = built-in)"),
            extension="qml", optional=True))
        self.addParameter(QgsProcessingParameterFile(
            self.HILLSHADE_STYLE, self.tr("Hillshade style (.qml, blank = built-in)"),
            extension="qml", optional=True))
        self.addParameter(QgsProcessingParameterFolderDestination(
            self.OUT_FOLDER, self.tr("Output folder")))
        self.addParameter(QgsProcessingParameterString(
            self.PREFIX, self.tr("File name prefix (e.g. project number)")))

    def processAlgorithm(self, parameters, context, feedback):
        source = self.parameterAsSource(parameters, self.AOI, context)
        if source is None:
            raise QgsProcessingException("Invalid AOI layer")
        buffer_ft = self.parameterAsDouble(parameters, self.BUFFER, context)
        interval = self.parameterAsDouble(parameters, self.INTERVAL, context)
        index_every = self.parameterAsInt(parameters, self.INDEX_EVERY, context)
        ds_choice = DATASETS[self.parameterAsEnum(parameters, self.DATASET, context)][1]
        clip = self.parameterAsBoolean(parameters, self.CLIP, context)
        cache = self.parameterAsFile(parameters, self.CACHE, context) or DEFAULT_CACHE
        dem_qml = self.parameterAsFile(parameters, self.DEM_STYLE, context)
        cont_qml = self.parameterAsFile(parameters, self.CONTOUR_STYLE, context)
        hs_qml = self.parameterAsFile(parameters, self.HILLSHADE_STYLE, context)
        out_folder = self.parameterAsString(parameters, self.OUT_FOLDER, context)
        prefix = self.parameterAsString(parameters, self.PREFIX, context).strip()
        prefix = "".join(c for c in prefix if c not in '<>:"/\\|?*').strip()
        if not prefix:
            raise QgsProcessingException("Enter a file name prefix")
        os.makedirs(out_folder, exist_ok=True)
        tag = f"{interval:g}ftcontours"
        out_dem = os.path.join(out_folder, f"{prefix}_ft.tif")
        out_raw = os.path.join(out_folder, f"{prefix}_{tag}.shp")
        out_smooth = os.path.join(out_folder, f"{prefix}_{tag}_smooth.shp")
        kind = self.KINDS[self.parameterAsEnum(parameters, self.KIND, context)]
        smooth_ft = self.parameterAsDouble(parameters, self.SMOOTH, context)
        min_loop = self.parameterAsDouble(parameters, self.MIN_LOOP, context)
        want_aerial = self.parameterAsBoolean(parameters, self.AERIAL, context)
        aerial_res = AERIAL_RES[self.parameterAsEnum(
            parameters, self.AERIAL_RESOLUTION, context)][1]
        aerial_year = AERIAL_YEAR_CHOICES[self.parameterAsEnum(
            parameters, self.AERIAL_YEAR, context)]

        # AOI as one geometry, per candidate dataset CRS
        geoms = [f.geometry() for f in source.getFeatures() if f.hasGeometry()]
        if not geoms:
            raise QgsProcessingException("The AOI layer has no polygons")
        aoi_src = QgsGeometry.unaryUnion(geoms)

        def aoi_in(epsg):
            g = QgsGeometry(aoi_src)
            ct = QgsCoordinateTransform(source.sourceCrs(),
                                        QgsCoordinateReferenceSystem(f"EPSG:{epsg}"),
                                        context.transformContext())
            g.transform(ct)
            return g.buffer(buffer_ft, 16) if buffer_ft > 0 else g

        candidates = [ds_choice] if ds_choice else ["2020_CSPC_Q2", "2020_CSPN_Q2"]
        hits = []
        for dataset in candidates:
            epsg = EPSG[dataset]
            aoi = aoi_in(epsg)
            index = tile_index(dataset, cache, feedback)
            hits = [r for r in index
                    if aoi.intersects(QgsGeometry.fromRect(QgsRectangle(*r[1:])))]
            if hits:
                break
            feedback.pushInfo(f"AOI is outside {dataset}")
        if not hits:
            raise QgsProcessingException("No DRCOG tiles cover this AOI")
        feedback.pushInfo(f"{dataset}: {len(hits)} tile(s): "
                          + ", ".join(h[0] for h in hits))

        # download
        tile_dir = os.path.join(cache, dataset)
        os.makedirs(tile_dir, exist_ok=True)
        paths = []
        with cf.ThreadPoolExecutor(6) as ex:
            futs = {ex.submit(download, f"{BUCKET}/{dataset}/{h[0]}.tif",
                              os.path.join(tile_dir, h[0] + ".tif")): h[0] for h in hits}
            for i, fut in enumerate(cf.as_completed(futs), 1):
                if feedback.isCanceled():
                    ex.shutdown(cancel_futures=True)
                    return {}
                paths.append(fut.result())
                feedback.setProgress(70.0 * i / len(hits))
                feedback.pushInfo(f"  [{i}/{len(hits)}] {futs[fut]}")

        # mosaic on the tiles' own grid
        tmp = tempfile.mkdtemp(prefix="drcog_dem_")
        vrt = gdal.BuildVRT(os.path.join(tmp, "tiles.vrt"), sorted(paths),
                            srcNodata=NODATA, VRTNodata=NODATA)
        gt = vrt.GetGeoTransform()
        rx, ry = gt[1], -gt[5]
        ox, oy = gt[0] % rx, gt[3] % ry
        bb = aoi.boundingBox()
        floor = lambda v, r, o: (int((v - o) // r)) * r + o
        ceil = lambda v, r, o: -(int((-(v - o)) // r)) * r + o
        bounds = (floor(bb.xMinimum(), rx, ox), floor(bb.yMinimum(), ry, oy),
                  ceil(bb.xMaximum(), rx, ox), ceil(bb.yMaximum(), ry, oy))
        srs = osr.SpatialReference()
        srs.ImportFromEPSG(epsg)
        warp_kw = dict(format="GTiff", outputBounds=bounds, xRes=rx, yRes=ry,
                       dstSRS=srs.ExportToWkt(), srcNodata=NODATA, dstNodata=NODATA,
                       resampleAlg="near", multithread=True,
                       creationOptions=["COMPRESS=DEFLATE", "PREDICTOR=3",
                                        "TILED=YES", "BIGTIFF=IF_SAFER"])
        if clip:
            cut = os.path.join(tmp, "aoi.gpkg")
            drv = ogr.GetDriverByName("GPKG")
            cds = drv.CreateDataSource(cut)
            lyr = cds.CreateLayer("aoi", srs, ogr.wkbUnknown)
            feat = ogr.Feature(lyr.GetLayerDefn())
            feat.SetGeometry(ogr.CreateGeometryFromWkt(aoi.asWkt()))
            lyr.CreateFeature(feat)
            feat = lyr = cds = None
            warp_kw.update(cutlineDSName=cut, cutlineLayer="aoi")
        feedback.pushInfo("Mosaicking...")
        ds = gdal.Warp(out_dem, vrt, **warp_kw)
        vrt = None
        if ds is None:
            raise QgsProcessingException("gdal.Warp failed: " + gdal.GetLastErrorMsg())
        # flag the DEM as raw (unsmoothed) so it is never mistaken for a
        # smoothed surface, e.g. in hydraulic modeling
        raw_note = (f"RAW bare-earth DEM, NOT smoothed. DRCOG 2020 lidar {dataset}, "
                    f"native {rx:g} ft grid, EPSG:{epsg}, elevations NAVD88 US survey "
                    f"feet. Tiles: {', '.join(sorted(h[0] for h in hits))}. "
                    "Smoothing (if any) was applied only to the *_smooth contours.")
        ds.SetMetadata({"DEM_TYPE": "RAW (unsmoothed)", "SOURCE": f"DRCOG 2020 lidar {dataset}",
                        "Z_UNITS": "US survey feet (NAVD88)", "NOTE": raw_note,
                        "TIFFTAG_IMAGEDESCRIPTION": raw_note})
        ds.GetRasterBand(1).SetDescription("Elevation ft NAVD88 - RAW DEM (unsmoothed)")
        ds.FlushCache()
        with open(os.path.join(out_folder, f"{prefix}_ft_README.txt"), "w") as f:
            f.write(f"{prefix}_ft.tif\n\n{raw_note}\n\nAOI buffer: {buffer_ft:g} ft\n")
        feedback.setProgress(80)
        if feedback.isCanceled():
            return {}

        results = {self.OUT_FOLDER: out_folder, "DEM": out_dem}
        _POST_PROCESSORS.clear()
        sort_key = [0]

        def load(layer_id, name, pp=None):
            # higher sort keys load higher in the Layers panel (QGIS 3.32+):
            # aerial at the bottom, then DEM, hillshade, and contours on top
            details = QgsProcessingContext.LayerDetails(name, context.project(), name)
            sort_key[0] += 1
            if hasattr(details, "layerSortKey"):
                details.layerSortKey = sort_key[0]
            if pp:
                _POST_PROCESSORS.append(pp)
                details.setPostProcessor(pp)
            context.addLayerToLoadOnCompletion(layer_id, details)

        # aerial imagery (optional), over the AOI + buffer rectangle
        if want_aerial:
            rect = aoi_in(AERIAL_EPSG).boundingBox()
            out_aerial, year = write_aerial(rect, out_folder, prefix, aerial_year,
                                            aerial_res, cache, feedback)
            if out_aerial:
                load(out_aerial, f"{prefix}_aerial{year}")
                results["AERIAL"] = out_aerial
            if feedback.isCanceled():
                return {}

        # contours

        # the DEM loads twice: colour ramp, and a hillshade above it (same file,
        # no extra output). Both are registered by layer id so they stay distinct.
        for name, qml, builtin, stretch in (
                (f"{prefix}_ft (RAW DEM)", dem_qml, BUILTIN_DEM_QML, True),
                (f"{prefix}_ft hillshade", hs_qml, BUILTIN_HILLSHADE_QML, False)):
            lyr = QgsRasterLayer(out_dem, name, "gdal")
            context.temporaryLayerStore().addMapLayer(lyr)
            load(lyr.id(), name, StyleFromQml(qml, builtin, stretch_raster=stretch))
        jobs = []
        if kind in ("Raw", "Both"):
            jobs.append(("raw", "CONTOURS_RAW", out_raw, 0.0))
        if kind in ("Smoothed", "Both"):
            jobs.append(("smoothed", "CONTOURS_SMOOTH", out_smooth, smooth_ft))
        for i, (label, key, path, sm) in enumerate(jobs):
            feedback.pushInfo(f"Contouring ({label}) at {interval:g} ft...")
            n = write_contours(ds, path, srs, interval, index_every, sm, min_loop,
                               feedback)
            feedback.pushInfo(f"  {n} contour lines")
            feedback.setProgress(80 + 20.0 * (i + 1) / len(jobs))
            if feedback.isCanceled():
                return {}
            name = os.path.splitext(os.path.basename(path))[0]
            load(path, name, StyleFromQml(cont_qml, BUILTIN_CONTOUR_QML))
            results[key] = path
        ds = None
        return results
