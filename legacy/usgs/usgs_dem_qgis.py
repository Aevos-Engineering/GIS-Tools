"""
USGS DEM + Contours - QGIS Processing tool

Finds the USGS 3DEP DEMs that cover an area of interest through The National
Map (TNM Access API), mosaics them into one GeoTIFF clipped to the AOI (plus
an optional buffer) in the CRS you choose, and generates contour shapefiles.
Same procedure as the DRCOG DEM + Contours tool, for sites outside DRCOG.

Install: Processing Toolbox > Python icon > "Add Script to Toolbox..." and pick
this file. The tool appears under Scripts > USGS > "USGS DEM + Contours".

Uses only what ships with QGIS (GDAL/OGR and the Python standard library).
"""
import base64
import concurrent.futures as cf
import json
import math
import os
import re
import tempfile
import time
import zlib
import urllib.parse
import urllib.request

import numpy as np
from osgeo import gdal, ogr, osr
from qgis.core import (QgsCoordinateReferenceSystem, QgsCoordinateTransform,
                       QgsGeometry, QgsProcessing, QgsProcessingAlgorithm,
                       QgsProcessingContext, QgsProcessingException,
                       QgsProcessingLayerPostProcessorInterface,
                       QgsColorRampShader, QgsRasterShader,
                       QgsSingleBandPseudoColorRenderer,
                       QgsProcessingParameterBoolean, QgsProcessingParameterCrs,
                       QgsProcessingParameterEnum,
                       QgsProcessingOutputString,
                       QgsProcessingParameterFeatureSource,
                       QgsProcessingParameterFile,
                       QgsProcessingParameterFolderDestination,
                       QgsProcessingParameterString,
                       QgsProcessingParameterNumber,
                       QgsProcessingOutputFile, QgsProcessingOutputRasterLayer,
                       QgsRectangle,
                       QgsUnitTypes)
from qgis.PyQt.QtCore import QCoreApplication

# Built-in copies of the office layer files (zlib + base64), applied to the
# outputs as they load, so the tool styles them without access to L:.
#   STYLE_DEM        QGIS_Sym_Raster_Elevation_ColorRamp.qml
#   STYLE_HILLSHADE  QGIS_Sym_Raster_Elevation_Hillshade.qml (z factor set to 2)
#   STYLE_CONTOUR    QGIS_Sym_Contour_5_Black_ELEV_Darker_Labels.qml (the Darker
#                    file plus the office 5 ft index labels, keyed on ELEV)
#   CONTOUR_LABELS   those labels alone, added to any contour style chosen
#                    in the tool that was saved without labels
STYLE_DEM = (
    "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")
STYLE_HILLSHADE = (
    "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")
STYLE_CONTOUR = (
    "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"
    "YR4SqW7mAn+adj7PKfD1fyV9Q7A=")

CONTOUR_LABELS = (
    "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"
    "HRP85g79/R/ys3yFl6TUl4W8/C9P+yZa")

ELEV_FIELD = "ELEV"
TNM_API = "https://tnmaccess.nationalmap.gov/api/v1/products"
S3 = "https://prd-tnm.s3.amazonaws.com/StagedProducts/Elevation"
FESM_1M = f"{S3}/1m/FullExtentSpatialMetadata/FESM_1m.gpkg"
PRODUCTS = {
    # key: (TNM dataset name, S3 folder for seamless tiles)
    "1m": ("Digital Elevation Model (DEM) 1 meter", None),
    "1/3": ("National Elevation Dataset (NED) 1/3 arc-second", "13"),
    "1": ("National Elevation Dataset (NED) 1 arc-second", "1"),
}
# (label, products in priority order)
CHOICES = [
    ("Best available: 1 m, gaps filled from 1/3 arc-second (~10 m)", ["1m", "1/3"]),
    ("1 m lidar DEM only", ["1m"]),
    ("1/3 arc-second (~10 m) only", ["1/3"]),
    ("1 arc-second (~30 m) only", ["1"]),
]
# how each product is described to the user: (name, native cell size text)
LABEL = {"1m": ("1 m lidar DEM", "1 m (3.3 ft)"),
         "1/3": ("1/3 arc-second DEM", "about 10 m (33 ft)"),
         "1": ("1 arc-second DEM", "about 30 m (100 ft)")}
# default output cell size per product: (foot CRS, metre CRS)
DEFAULT_RES = {"1m": (2.0, 1.0), "1/3": (10.0, 3.0), "1": (30.0, 10.0)}
NODATA = -999999.0
M_TO_FTUS = 3937.0 / 1200.0
DEFAULT_CACHE = os.path.join(os.path.expanduser("~"), ".cache", "usgs_dem")
CELL_RE = re.compile(r"[ns]\d{2}[ew]\d{3}", re.I)
for _k, _v in dict(GDAL_DISABLE_READDIR_ON_OPEN="EMPTY_DIR", GDAL_HTTP_MAX_RETRY="5",
                   GDAL_HTTP_RETRY_DELAY="2", GDAL_HTTP_MULTIRANGE="YES").items():
    gdal.SetConfigOption(_k, gdal.GetConfigOption(_k) or _v)


def _get(url, timeout=90, tries=4):
    for i in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=timeout) as r:
                return r.read()
        except OSError:
            if i == tries - 1:
                raise
            time.sleep(2 ** i)


def _exists(url):
    for i in range(3):
        try:
            req = urllib.request.Request(url, method="HEAD")
            with urllib.request.urlopen(req, timeout=30) as r:
                return r.status == 200
        except urllib.error.HTTPError:
            return False
        except OSError:
            time.sleep(2 ** i)
    return False


def meta_url(url, product):
    """USGS metadata XML that sits next to each tile."""
    base = url.split("?")[0].rsplit(".", 1)[0] + ".xml"
    return base.replace("/TIFF/", "/metadata/") if product == "1m" else base


def project_of(tile):
    """1 m tiles carry their lidar project in the name, e.g.
    USGS_1M_13_x51y430_CO_EasternColorado_2018_A18."""
    m = re.match(r"USGS_1M_\d+_x\d+y\d+_(.+)$", tile)
    return m.group(1) if m else "3DEP seamless"


def dedupe(rows, product):
    """Seamless (arc-second) products: one file per 1 degree cell, preferring
    'current' over 'historical' and then the newest. 1 m: one per file name."""
    best = {}
    for r in rows:
        m = CELL_RE.search(r["tile"]) if product != "1m" else None
        key = m.group(0).lower() if m else r["tile"]
        rank = ("/current/" in r["url"], r["date"])
        if key not in best or rank > best[key][0]:
            best[key] = (rank, r)
    return [v[1] for v in best.values()]


def tnm_query(product, aoi_ll):
    """TNM Access API: [{tile, url, date, rect}] of GeoTIFFs touching the AOI."""
    b = aoi_ll.boundingBox()
    items, offset = [], 0
    while True:
        q = urllib.parse.urlencode({
            "datasets": PRODUCTS[product][0], "prodFormats": "GeoTIFF",
            "bbox": f"{b.xMinimum():.6f},{b.yMinimum():.6f},"
                    f"{b.xMaximum():.6f},{b.yMaximum():.6f}",
            "outputFormat": "JSON", "max": 500, "offset": offset})
        js = json.loads(_get(f"{TNM_API}?{q}"))
        if js.get("errors"):
            raise RuntimeError(f"TNM API error: {js['errors']}")
        batch = js.get("items") or []
        items += batch
        offset += len(batch)
        if not batch or offset >= int(js.get("total") or 0):
            break
    rows = []
    for it in items:
        url = it.get("downloadURL") or (it.get("urls") or {}).get("TIFF") or ""
        if not url.lower().split("?")[0].endswith((".tif", ".tiff")):
            continue
        bb = it.get("boundingBox") or {}
        if bb and not aoi_ll.intersects(QgsGeometry.fromRect(QgsRectangle(
                bb["minX"], bb["minY"], bb["maxX"], bb["maxY"]))):
            continue
        rows.append({"tile": os.path.splitext(os.path.basename(url.split("?")[0]))[0],
                     "url": url, "date": str(it.get("publicationDate") or "")})
    return dedupe(rows, product)


def s3_query(product, aoi_ll, context):
    """Find the same files directly in the prd-tnm bucket (no API)."""
    b = aoi_ll.boundingBox()
    cands = []
    if product == "1m":
        ds = ogr.Open("/vsicurl/" + FESM_1M)
        if ds is None:
            raise QgsProcessingException("Could not open " + FESM_1M)
        lyr = ds.GetLayer(0)
        lyr.SetSpatialFilterRect(b.xMinimum(), b.yMinimum(), b.xMaximum(), b.yMaximum())
        projects = []
        for f in lyr:
            g = QgsGeometry.fromWkt(f.GetGeometryRef().ExportToWkt())
            if g.intersects(aoi_ll):
                projects.append((f.GetField("product_link").rstrip("/"),
                                 str(f.GetField("pub_date"))[:10].replace("/", "-")))
        ds = None
        zone = lambda lon: int((lon + 180) // 6) + 1
        for link, date in projects:
            proj = link.split("/")[-1]
            for z in range(zone(b.xMinimum()) - 1, zone(b.xMaximum()) + 2):
                g = QgsGeometry(aoi_ll)
                g.transform(QgsCoordinateTransform(
                    QgsCoordinateReferenceSystem("EPSG:4326"),
                    QgsCoordinateReferenceSystem(f"EPSG:{26900 + z}"),
                    context.transformContext()))
                ub = g.boundingBox()
                # tiles are named by their upper-left corner in 10 km units
                for x in range(int(ub.xMinimum() // 1e4), int(ub.xMaximum() // 1e4) + 1):
                    for y in range(int(ub.yMinimum() // 1e4) + 1,
                                   int(ub.yMaximum() // 1e4) + 2):
                        cell = QgsGeometry.fromRect(QgsRectangle(
                            x * 1e4, (y - 1) * 1e4, (x + 1) * 1e4, y * 1e4))
                        if not cell.intersects(g):
                            continue
                        name = f"USGS_1M_{z}_x{x}y{y}_{proj}"
                        cands.append({"tile": name, "date": date,
                                      "url": f"{link}/TIFF/{name}.tif"})
    else:
        folder = PRODUCTS[product][1]
        for lat in range(math.floor(b.yMinimum()) + 1, math.floor(b.yMaximum()) + 2):
            for lon in range(math.floor(b.xMinimum()), math.floor(b.xMaximum()) + 1):
                if not aoi_ll.intersects(QgsGeometry.fromRect(
                        QgsRectangle(lon, lat - 1, lon + 1, lat))):
                    continue
                cell = f"{'n' if lat >= 0 else 's'}{abs(lat):02d}" \
                       f"{'w' if lon < 0 else 'e'}{abs(lon):03d}"
                name = f"USGS_{folder}_{cell}"
                cands.append({"tile": name, "date": "",
                              "url": f"{S3}/{folder}/TIFF/current/{cell}/{name}.tif"})
    with cf.ThreadPoolExecutor(16) as ex:
        ok = list(ex.map(lambda c: _exists(c["url"]), cands))
    return dedupe([c for c, k in zip(cands, ok) if k], product)


def find_tiles(product, aoi_ll, context, feedback):
    """Tiles for one product, newest publication first."""
    try:
        rows = tnm_query(product, aoi_ll)
    except Exception as e:
        feedback.pushInfo(f"TNM Access API unavailable ({type(e).__name__}); "
                          "looking in the USGS S3 bucket directly")
        rows = s3_query(product, aoi_ll, context)
    return sorted(rows, key=lambda r: r["date"], reverse=True)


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


def state_plane(lonlat_rect):
    """NAD83(2011) State Plane feet zone containing the rectangle, or None."""
    try:
        from pyproj.aoi import AreaOfInterest
        from pyproj.database import query_crs_info
        from pyproj.enums import PJType
    except ImportError:
        return None
    r = lonlat_rect
    infos = query_crs_info(auth_name="EPSG", pj_types=PJType.PROJECTED_CRS,
                           area_of_interest=AreaOfInterest(
                               r.xMinimum(), r.yMinimum(), r.xMaximum(), r.yMaximum()),
                           contains=True)
    cands = [i for i in infos if not i.deprecated and i.name.startswith("NAD83(2011) / ")
             and ("(ftUS)" in i.name or "(ft)" in i.name)
             and not re.search(r"UTM|Conus|Albers|LCC|Lambert", i.name)]
    if not cands:
        return None
    a = lambda i: ((i.area_of_use.east - i.area_of_use.west) *
                   (i.area_of_use.north - i.area_of_use.south))
    return QgsCoordinateReferenceSystem(f"EPSG:{min(cands, key=a).code}")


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


def write_contours(dem_ds, out_path, srs, interval, index_every, z_units,
                   smooth=0.0, min_loop=0.0, feedback=None):
    """Contour dem_ds into a shapefile with ELEV, INDEX, UNITS. With smooth > 0
    the DEM is Gaussian-blurred (sigma in CRS units), closed loops shorter than
    min_loop are dropped and lines are Chaikin-smoothed."""
    band = dem_ds.GetRasterBand(1)
    res = abs(dem_ds.GetGeoTransform()[1])
    if smooth > 0:
        z = band.ReadAsArray().astype("float64")
        valid = z != NODATA
        zs = gaussian_blur(z, valid, smooth / res)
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
    step = interval * index_every
    n = 0
    lyr.StartTransaction()
    for f in tmp:
        g = f.GetGeometryRef()
        elev = f.GetField("ELEV")
        if smooth > 0:
            pts = np.array(g.GetPoints())[:, :2]
            closed = len(pts) > 3 and np.allclose(pts[0], pts[-1])
            if closed and g.Length() < min_loop:
                continue
            g = g.Simplify(res / 2)
            pts = np.array(g.GetPoints())[:, :2]
            if len(pts) > 2:
                line = ogr.Geometry(ogr.wkbLineString)
                for x, y in chaikin(pts, closed):
                    line.AddPoint_2D(float(x), float(y))
                g = line.Simplify(res / 20)
        o = ogr.Feature(lyr.GetLayerDefn())
        o.SetGeometry(g)
        o.SetField("ELEV", elev)
        r = round(elev / step, 6)
        o.SetField("INDEX", int(abs(r - round(r)) < 1e-6))
        o.SetField("UNITS", z_units)
        lyr.CreateFeature(o)
        n += 1
    lyr.CommitTransaction()
    lyr = ods = tmp = tmp_ds = None
    return n


def remap_qml_fields(text, fields, target=ELEV_FIELD):
    """Point a contour layer file's elevation field (e.g. ELEVATION) at this
    tool's field. Returns (new_text, {old: new})."""
    # only names the symbology and labels use (rule filters, label field,
    # graduated/categorized attribute, expressions), not the form/field config
    refs = set(re.findall(r'\b(?:attr|fieldName)="([A-Za-z_]\w*)"', text))
    refs |= set(re.findall(r'&quot;([A-Za-z_]\w*)&quot;', text))
    have = {f.upper() for f in fields}
    mapping = {r: target for r in refs
               if r.upper() not in have and re.search(r"elev|contour|height|^z$", r, re.I)}
    for old, new in mapping.items():
        text = re.sub(r"\b%s\b" % re.escape(old), new, text)
    return text, mapping


def fit_ramp(layer):
    """Re-run the layer file's own min/max rule (e.g. 2-98% cumulative cut) on
    this DEM and spread the pseudocolor ramp over that range, keeping its
    colours; the saved values came from another site. Returns the range."""
    r = layer.renderer()
    if not isinstance(r, QgsSingleBandPseudoColorRenderer) or r.shader() is None:
        return False
    fn = r.shader().rasterShaderFunction()
    items = fn.colorRampItemList()
    if len(items) < 2:
        return False
    dp, mmo = layer.dataProvider(), r.minMaxOrigin()
    lo, hi = items[0].value, items[-1].value
    if mmo.limits() == mmo.CumulativeCut:
        zmin, zmax = dp.cumulativeCut(1, mmo.cumulativeCutLower(),
                                      mmo.cumulativeCutUpper())
    elif mmo.limits() == mmo.StdDev:
        st = dp.bandStatistics(1)
        zmin = st.mean - mmo.stdDevFactor() * st.stdDev
        zmax = st.mean + mmo.stdDevFactor() * st.stdDev
    else:
        st = dp.bandStatistics(1)
        zmin, zmax = st.minimumValue, st.maximumValue
    if hi <= lo or not zmax > zmin:
        return False
    for it in items:
        it.value = zmin + (it.value - lo) / (hi - lo) * (zmax - zmin)
    new = QgsColorRampShader(zmin, zmax)
    new.setColorRampType(fn.colorRampType())
    new.setClassificationMode(fn.classificationMode())
    new.setClip(fn.clip())
    if fn.sourceColorRamp():
        new.setSourceColorRamp(fn.sourceColorRamp().clone())
    new.setColorRampItemList(items)
    shader = QgsRasterShader(zmin, zmax)
    shader.setRasterShaderFunction(new)
    r.setShader(shader)
    r.setClassificationMin(zmin)
    r.setClassificationMax(zmax)
    return zmin, zmax


_STYLERS = []  # keep Python post-processors alive until QGIS calls them


class LayerStyler(QgsProcessingLayerPostProcessorInterface):
    """Applies a .qml to an output layer as it is added to the map, and saves it
    next to the file so it loads the same way next time."""

    BUILT_IN = {"dem": "STYLE_DEM", "hillshade": "STYLE_HILLSHADE",
                "contour": "STYLE_CONTOUR"}

    def __init__(self, qml, kind):
        super().__init__()
        self.qml, self.kind = qml, kind  # qml: a .qml path, or "" = built-in

    def postProcessLayer(self, layer, context, feedback):
        if self.qml:
            if not os.path.exists(self.qml):
                feedback.reportError(f"Layer file not found, built-in style used: "
                                     f"{self.qml}", fatalError=False)
                self.qml = ""
        if self.qml:
            with open(self.qml, encoding="utf-8") as f:
                text, what = f.read(), self.qml
        else:
            text = zlib.decompress(base64.b64decode(
                globals()[self.BUILT_IN[self.kind]])).decode("utf-8")
            what = "built-in style"
        if self.kind == "contour" and "<labeling" not in text:
            # style saved without its labels: add the office 5 ft index labels
            labels = zlib.decompress(base64.b64decode(CONTOUR_LABELS)).decode("utf-8")
            text = text.replace("</qgis>", labels + "\n</qgis>", 1)
            text = re.sub(r'(<qgis\b[^>]*?)\s+labelsEnabled="[^"]*"', r"\1", text, 1)
            text = text.replace("<qgis ", '<qgis labelsEnabled="1" ', 1)
            feedback.pushInfo("Contour style has no labels; added 5 ft index labels")
        if self.kind == "contour":
            text, mapping = remap_qml_fields(text, layer.fields().names())
            if mapping:
                feedback.pushInfo("Contour style: field " + ", ".join(
                    f"{k} -> {v}" for k, v in mapping.items()))
        fd, path = tempfile.mkstemp(suffix=".qml")
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
        msg, ok = layer.loadNamedStyle(path)
        os.remove(path)
        if not ok:
            feedback.reportError(f"Could not apply {what}: {msg}", fatalError=False)
            return
        rng = fit_ramp(layer) if self.kind == "dem" else None
        if rng:
            feedback.pushInfo(f"Elevation colour ramp fitted to this DEM: "
                              f"{rng[0]:.1f} to {rng[1]:.1f}")
        layer.saveNamedStyle(os.path.splitext(layer.source().split("|")[0])[0] + ".qml")
        layer.triggerRepaint()


def with_style(details, qml, kind, order, enabled=True):
    """Style the layer as it loads; `order` stacks the outputs in the layer tree
    (higher = nearer the top): DEM 1, hillshade 2, contours 3+."""
    details.layerSortKey = order
    if not enabled:
        return details
    styler = LayerStyler(qml, kind)
    _STYLERS.append(styler)
    details.setPostProcessor(styler)
    return details


class UsgsDemAlgorithm(QgsProcessingAlgorithm):
    AOI, PRODUCT, BUFFER, CRS, RES, ZUNITS = (
        "AOI", "PRODUCT", "BUFFER", "CRS", "CELL_SIZE", "Z_UNITS")
    INTERVAL, INDEX_EVERY, KIND, SMOOTH, MIN_LOOP = (
        "INTERVAL", "INDEX_EVERY", "CONTOUR_TYPE", "SMOOTHING", "MIN_LOOP")
    CLIP, DOWNLOAD, CACHE, SHOW = "CLIP", "DOWNLOAD", "CACHE", "SHOW_SUMMARY"
    STYLE, DEM_STYLE, CONT_STYLE = "APPLY_STYLES", "DEM_STYLE", "CONTOUR_STYLE"
    HILL_STYLE, OUT_HILL = "HILLSHADE_STYLE", "OUTPUT_HILLSHADE"
    SUMMARY = "SOURCE_SUMMARY"
    FOLDER, PREFIX = "OUTPUT_FOLDER", "PREFIX"
    OUT_DEM, OUT_CONT, OUT_SMOOTH = (
        "OUTPUT_DEM", "OUTPUT_CONTOURS", "OUTPUT_CONTOURS_SMOOTHED")
    RAW_NOTE = ("RAW DEM: bare-earth elevations straight from USGS 3DEP, mosaicked "
                "and resampled only. Not smoothed, filled or hydro-conditioned.")
    KINDS = ["Raw", "Smoothed", "Both"]
    ZU = [("US survey feet", "ftUS", M_TO_FTUS), ("Metres", "m", 1.0)]

    def tr(self, s):
        return QCoreApplication.translate("UsgsDem", s)

    def createInstance(self):
        return UsgsDemAlgorithm()

    def name(self):
        return "usgsdemcontours"

    def displayName(self):
        return self.tr("USGS DEM + Contours")

    def group(self):
        return self.tr("USGS")

    def groupId(self):
        return "usgs"

    def shortHelpString(self):
        return self.tr(
            "Finds the USGS 3DEP DEMs covering the AOI polygon(s) through The "
            "National Map (TNM Access API; if the API is down, USGS's S3 bucket is "
            "searched directly), mosaics them into one GeoTIFF clipped to the AOI "
            "plus buffer, and writes contours.\n\n"
            "Best available uses the 1 m lidar DEM, newest project first, and fills "
            "any part of the AOI it doesn't cover from the 1/3 arc-second (~10 m) DEM.\n\n"
            "Output CRS: leave blank to use the AOI layer's CRS. If that is lat/long, "
            "the NAD83(2011) State Plane feet zone the AOI falls in is used. Buffer, "
            "cell size, smoothing strength and loop length are in output CRS units "
            "(feet for state plane). Cell size 0 = 2 ft (1 m in a metre CRS) for "
            "1 m data, 10 ft (3 m) for 1/3 arc-second.\n\n"
            "Contour type: Raw traces the DEM as is. Smoothed blurs the DEM first "
            "(smoothing strength = Gaussian sigma; larger is smoother), drops closed "
            "loops shorter than the minimum loop length, and rounds the lines. Both "
            "writes two shapefiles. INDEX = 1 marks every Nth contour.\n\n"
            "When it finishes, a window shows which USGS data went into the DEM "
            "(1 m lidar or 1/3 arc-second, how much of the AOI each covers, project "
            "and publication date). The same summary is saved next to the DEM as "
            "<name>_source.txt and in the DEM layer's name.\n\n"
            "USGS files are cloud-optimized, so only the part covering the AOI is "
            "read over the web. Tick 'Download whole tiles' to keep full tiles in "
            "the cache folder for reuse.")

    def initAlgorithm(self, config=None):
        self.addParameter(QgsProcessingParameterFeatureSource(
            self.AOI, self.tr("Area of interest"),
            [QgsProcessing.TypeVectorPolygon]))
        self.addParameter(QgsProcessingParameterNumber(
            self.BUFFER, self.tr("Buffer around AOI (output CRS units, 0 = clip exactly)"),
            QgsProcessingParameterNumber.Double, 0.0, minValue=0.0))
        self.addParameter(QgsProcessingParameterCrs(
            self.CRS, self.tr("Output CRS (blank = AOI layer's CRS)"), optional=True))
        self.addParameter(QgsProcessingParameterEnum(
            self.PRODUCT, self.tr("USGS DEM"), [c[0] for c in CHOICES], defaultValue=0))
        self.addParameter(QgsProcessingParameterNumber(
            self.INTERVAL, self.tr("Contour interval (elevation units)"),
            QgsProcessingParameterNumber.Double, 1.0, minValue=0.01))
        self.addParameter(QgsProcessingParameterNumber(
            self.INDEX_EVERY, self.tr("Index contour every Nth line"),
            QgsProcessingParameterNumber.Integer, 5, minValue=1))
        self.addParameter(QgsProcessingParameterEnum(
            self.KIND, self.tr("Contour type"), self.KINDS, defaultValue=2))
        self.addParameter(QgsProcessingParameterNumber(
            self.SMOOTH, self.tr("Smoothing strength (output CRS units, smoothed contours)"),
            QgsProcessingParameterNumber.Double, 4.0, minValue=0.5))
        self.addParameter(QgsProcessingParameterNumber(
            self.MIN_LOOP, self.tr("Drop closed loops shorter than (output CRS units, "
                                   "smoothed contours)"),
            QgsProcessingParameterNumber.Double, 70.0, minValue=0.0))
        self.addParameter(QgsProcessingParameterEnum(
            self.ZUNITS, self.tr("Elevation units"), [z[0] for z in self.ZU],
            defaultValue=0))
        self.addParameter(QgsProcessingParameterNumber(
            self.RES, self.tr("Cell size (output CRS units, 0 = auto)"),
            QgsProcessingParameterNumber.Double, 0.0, minValue=0.0))
        self.addParameter(QgsProcessingParameterBoolean(
            self.CLIP, self.tr("Clip to AOI shape (off = rectangular extent)"), True))
        self.addParameter(QgsProcessingParameterBoolean(
            self.DOWNLOAD, self.tr("Download whole tiles to the cache folder"), False))
        self.addParameter(QgsProcessingParameterFile(
            self.CACHE, self.tr("Tile cache folder"),
            behavior=QgsProcessingParameterFile.Folder,
            defaultValue=DEFAULT_CACHE, optional=True))
        self.addParameter(QgsProcessingParameterBoolean(
            self.SHOW, self.tr("Show a data source summary when finished"), True))
        self.addParameter(QgsProcessingParameterBoolean(
            self.STYLE, self.tr("Style the outputs and add a hillshade layer "
                                "(contours on top, then hillshade, then DEM)"), True))
        self.addParameter(QgsProcessingParameterFile(
            self.DEM_STYLE, self.tr("DEM layer file (.qml, blank = built-in style)"),
            extension="qml", optional=True))
        self.addParameter(QgsProcessingParameterFile(
            self.HILL_STYLE, self.tr("Hillshade layer file (.qml, blank = built-in style)"),
            extension="qml", optional=True))
        self.addParameter(QgsProcessingParameterFile(
            self.CONT_STYLE, self.tr("Contour layer file (.qml, blank = built-in style)"),
            extension="qml", optional=True))
        self.addParameter(QgsProcessingParameterFolderDestination(
            self.FOLDER, self.tr("Output folder")))
        self.addParameter(QgsProcessingParameterString(
            self.PREFIX, self.tr("File name prefix (e.g. project number)"), "site"))
        self.addOutput(QgsProcessingOutputRasterLayer(self.OUT_DEM, self.tr("DEM")))
        self.addOutput(QgsProcessingOutputFile(self.OUT_CONT, self.tr("Contours (raw)")))
        self.addOutput(QgsProcessingOutputFile(self.OUT_SMOOTH, self.tr("Contours (smoothed)")))
        self.addOutput(QgsProcessingOutputRasterLayer(self.OUT_HILL, self.tr("Hillshade")))
        self.addOutput(QgsProcessingOutputString(
            self.SUMMARY, self.tr("Data source summary")))

    def processAlgorithm(self, parameters, context, feedback):
        source = self.parameterAsSource(parameters, self.AOI, context)
        if source is None:
            raise QgsProcessingException("Invalid AOI layer")
        buffer = self.parameterAsDouble(parameters, self.BUFFER, context)
        dst_crs = self.parameterAsCrs(parameters, self.CRS, context)
        order = CHOICES[self.parameterAsEnum(parameters, self.PRODUCT, context)][1]
        interval = self.parameterAsDouble(parameters, self.INTERVAL, context)
        index_every = self.parameterAsInt(parameters, self.INDEX_EVERY, context)
        kind = self.KINDS[self.parameterAsEnum(parameters, self.KIND, context)]
        smooth = self.parameterAsDouble(parameters, self.SMOOTH, context)
        min_loop = self.parameterAsDouble(parameters, self.MIN_LOOP, context)
        _, z_units, z_scale = self.ZU[self.parameterAsEnum(parameters, self.ZUNITS, context)]
        res = self.parameterAsDouble(parameters, self.RES, context)
        clip = self.parameterAsBoolean(parameters, self.CLIP, context)
        dl = self.parameterAsBoolean(parameters, self.DOWNLOAD, context)
        cache = self.parameterAsFile(parameters, self.CACHE, context) or DEFAULT_CACHE
        folder = self.parameterAsFileOutput(parameters, self.FOLDER, context)
        prefix = self.parameterAsString(parameters, self.PREFIX, context).strip()
        prefix = re.sub(r'[\\/:*?"<>|]+', "_", prefix) or "site"
        zu = "ft" if z_units == "ftUS" else "m"
        iv = f"{interval:g}".replace(".", "p")
        os.makedirs(folder, exist_ok=True)
        out_dem = os.path.join(folder, f"{prefix}_{zu}.tif")
        out_raw = os.path.join(folder, f"{prefix}_{iv}{zu}contours.shp")
        out_smooth = os.path.join(folder, f"{prefix}_{iv}{zu}contours_smooth.shp")
        self._show = self.parameterAsBoolean(parameters, self.SHOW, context)
        self._summary = None
        styled = self.parameterAsBoolean(parameters, self.STYLE, context)
        dem_qml = self.parameterAsFile(parameters, self.DEM_STYLE, context) or ""
        cont_qml = self.parameterAsFile(parameters, self.CONT_STYLE, context) or ""
        hill_qml = self.parameterAsFile(parameters, self.HILL_STYLE, context) or ""

        geoms = [f.geometry() for f in source.getFeatures() if f.hasGeometry()]
        if not geoms:
            raise QgsProcessingException("The AOI layer has no polygons")
        aoi_src = QgsGeometry.unaryUnion(geoms)
        wgs84 = QgsCoordinateReferenceSystem("EPSG:4326")

        def to(g, a, b):
            g = QgsGeometry(g)
            g.transform(QgsCoordinateTransform(a, b, context.transformContext()))
            return g

        # output CRS
        if not dst_crs.isValid():
            dst_crs = source.sourceCrs()
            if dst_crs.isGeographic():
                ll = to(aoi_src, dst_crs, wgs84).boundingBox()
                dst_crs = state_plane(ll)
                if dst_crs is None:
                    zone = int((ll.center().x() + 180) // 6) + 1
                    dst_crs = QgsCoordinateReferenceSystem(f"EPSG:{26900 + zone}")
        if dst_crs.isGeographic():
            raise QgsProcessingException("Choose a projected output CRS")
        unit_name = QgsUnitTypes.toString(dst_crs.mapUnits()).lower()
        feet = "feet" in unit_name or "foot" in unit_name
        feedback.pushInfo(f"Output CRS: {dst_crs.authid()} {dst_crs.description()}")

        aoi = to(aoi_src, source.sourceCrs(), dst_crs)
        if buffer > 0:
            aoi = aoi.buffer(buffer, 16)
        aoi_ll = to(aoi, dst_crs, wgs84)

        # tiles, best product first; lower products only if needed
        found = {}

        def tiles_for(p):
            if p not in found:
                feedback.pushInfo(f"Looking for USGS {p} DEM tiles...")
                found[p] = find_tiles(p, aoi_ll, context, feedback)
                feedback.pushInfo(f"  {len(found[p])} tile(s): "
                                  + ", ".join(t["tile"] for t in found[p]))
            return found[p]

        if not tiles_for(order[0]) and len(order) > 1:
            tiles_for(order[1])
        if not any(found.values()):
            raise QgsProcessingException("No USGS DEM tiles cover this AOI")
        feedback.setProgress(10)

        # output grid snapped to the cell size
        best = order[0] if found[order[0]] else order[-1]
        res = res or DEFAULT_RES[best][0 if feet else 1]
        bb = aoi.boundingBox()
        x0, y0 = math.floor(bb.xMinimum() / res) * res, math.ceil(bb.yMaximum() / res) * res
        w = int(math.ceil((bb.xMaximum() - x0) / res))
        h = int(math.ceil((y0 - bb.yMinimum()) / res))
        gt = (x0, res, 0.0, y0, 0.0, -res)
        wkt = dst_crs.toWkt(QgsCoordinateReferenceSystem.WKT_PREFERRED_GDAL)
        srs = osr.SpatialReference()
        srs.ImportFromWkt(wkt)
        srs.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
        feedback.pushInfo(f"Grid: {res:g} {'ft' if feet else 'm'} cells, {w} x {h}")

        # AOI mask (cells touched by the AOI)
        mdrv = gdal.GetDriverByName("MEM")
        mask_ds = mdrv.Create("", w, h, 1, gdal.GDT_Byte)
        mask_ds.SetGeoTransform(gt)
        mask_ds.SetProjection(wkt)
        vds = ogr.GetDriverByName("Memory").CreateDataSource("aoi")
        vl = vds.CreateLayer("aoi", srs, ogr.wkbUnknown)
        feat = ogr.Feature(vl.GetLayerDefn())
        feat.SetGeometry(ogr.CreateGeometryFromWkt(aoi.asWkt()))
        vl.CreateFeature(feat)
        gdal.RasterizeLayer(mask_ds, [1], vl, burn_values=[1], options=["ALL_TOUCHED=TRUE"])
        need = mask_ds.ReadAsArray().astype(bool) if clip else np.ones((h, w), bool)
        mask_ds = feat = vl = vds = None

        z = np.full((h, w), NODATA, dtype="float32")
        filled = {}
        for step, p in enumerate(order):
            missing = (need & (z == NODATA)).sum() / max(need.sum(), 1)
            if missing == 0:
                break
            if step > 0 and found.get(order[0]):
                feedback.pushInfo(f"{missing:.1%} of the AOI has no {order[0]} data; "
                                  f"filling from {p}")
            tiles = tiles_for(p)
            if not tiles:
                continue
            if dl:
                d = os.path.join(cache, p.replace("/", "_"))
                os.makedirs(d, exist_ok=True)
                feedback.pushInfo(f"Downloading {len(tiles)} {p} tile(s) to {d}...")
                with cf.ThreadPoolExecutor(4) as ex:
                    srcs = list(ex.map(lambda t: download(
                        t["url"], os.path.join(d, os.path.basename(t["url"]))), tiles))
            else:
                srcs = ["/vsicurl/" + t["url"] for t in tiles]
            if feedback.isCanceled():
                return {}
            feedback.pushInfo(f"Reading {p} tiles...")
            # gdal.Warp: later sources overwrite earlier ones, so newest goes last
            ds = gdal.Warp("", srcs[::-1], format="MEM", dstSRS=wkt,
                           outputBounds=(x0, y0 - h * res, x0 + w * res, y0),
                           width=w, height=h, resampleAlg="bilinear",
                           srcNodata=NODATA, dstNodata=NODATA, outputType=gdal.GDT_Float32,
                           multithread=True)
            if ds is None:
                raise QgsProcessingException("gdal.Warp failed: " + gdal.GetLastErrorMsg())
            a = ds.GetRasterBand(1).ReadAsArray()
            ds = None
            ok = need & (z == NODATA) & (a != NODATA) & np.isfinite(a)
            z[ok] = a[ok] * z_scale
            filled[p] = int(ok.sum())
            feedback.setProgress(10 + 60.0 * (step + 1) / len(order))
        gap = int((need & (z == NODATA)).sum())
        if gap:
            feedback.reportError(f"{gap:,} cells in the AOI have no USGS elevation data",
                                 fatalError=False)
        if clip:
            z[~need] = NODATA

        mem = mdrv.Create("", w, h, 1, gdal.GDT_Float32)
        mem.SetGeoTransform(gt)
        mem.SetProjection(wkt)
        mb = mem.GetRasterBand(1)
        mb.SetNoDataValue(NODATA)
        mb.SetDescription(f"RAW elevation ({z_units}, NAVD88)")
        mb.WriteArray(z)
        del z
        ds = gdal.GetDriverByName("GTiff").CreateCopy(
            out_dem, mem, options=["COMPRESS=DEFLATE", "PREDICTOR=3", "TILED=YES",
                                   "BIGTIFF=IF_SAFER"])
        mem = None
        if ds is None:
            raise QgsProcessingException("Could not write " + out_dem)

        # what data went in, so nobody mistakes 10 m data for 1 m (or vice versa)
        summary, detail, layer_name = self.describe(
            order, found, filled, int(need.sum()), gap, res, "ft" if feet else "m",
            dst_crs, z_units)
        summary = self.RAW_NOTE + "\n\n" + summary
        layer_name = f"{prefix}_{zu} (RAW DEM) - " + layer_name.replace("USGS DEM - ", "USGS ")
        ds.SetMetadata({"DEM_TYPE": "RAW", "DEM_NOTE": self.RAW_NOTE,
                        "USGS_SOURCE_SUMMARY": summary, "USGS_SOURCE_TILES": detail})
        ds.SetMetadataItem("TIFFTAG_IMAGEDESCRIPTION", self.RAW_NOTE)
        ds.FlushCache()
        with open(os.path.join(folder, f"{prefix}_{zu}_source.txt"), "w") as f:
            f.write(summary + "\n\n" + detail + "\n")
        feedback.pushInfo("\n" + "=" * 60 + "\n" + summary + "\n" + "=" * 60)
        self._summary = (summary, detail)
        context.addLayerToLoadOnCompletion(out_dem, with_style(
            QgsProcessingContext.LayerDetails(layer_name, context.project(), self.OUT_DEM),
            dem_qml, "dem", 1, enabled=styled))
        if styled:
            # hillshade: a small VRT over the DEM, drawn with the hillshade style
            out_hill = os.path.join(folder, f"{prefix}_{zu}_hillshade.vrt")
            gdal.BuildVRT(out_hill, [out_dem])
            context.addLayerToLoadOnCompletion(out_hill, with_style(
                QgsProcessingContext.LayerDetails(f"{prefix}_{zu} hillshade",
                                                  context.project(), self.OUT_HILL),
                hill_qml, "hillshade", 2))
        feedback.setProgress(80)

        # contours
        results = {self.OUT_DEM: out_dem, self.SUMMARY: summary}
        if styled:
            results[self.OUT_HILL] = out_hill
        jobs = []
        if kind in ("Raw", "Both"):
            jobs.append(("raw", self.OUT_CONT, out_raw, 0.0))
        if kind in ("Smoothed", "Both"):
            jobs.append(("smoothed", self.OUT_SMOOTH, out_smooth, smooth))
        for i, (label, key, path, sm) in enumerate(jobs):
            if not path:
                feedback.pushInfo(f"No output set for {label} contours; skipped")
                continue
            feedback.pushInfo(f"Contouring ({label}) at {interval:g} {z_units}...")
            n = write_contours(ds, path, srs, interval, index_every, z_units, sm,
                               min_loop, feedback)
            feedback.pushInfo(f"  {n} contour lines")
            feedback.setProgress(80 + 20.0 * (i + 1) / len(jobs))
            if feedback.isCanceled():
                return {}
            name = os.path.splitext(os.path.basename(path))[0]
            context.addLayerToLoadOnCompletion(path, with_style(
                QgsProcessingContext.LayerDetails(name, context.project(), key),
                cont_qml, "contour", 3 + i, enabled=styled))
            results[key] = path
        ds = None
        return results

    @staticmethod
    def describe(order, found, filled, n_aoi, gap, res, unit, crs, z_units):
        """Plain-language summary of the source data, tile detail, layer name."""
        used = [p for p in order if filled.get(p)]
        lines, names = [], []
        for p in used:
            tiles = found[p]
            pct = 100.0 * filled[p] / max(n_aoi, 1)
            projects = {}
            for t in tiles:
                projects.setdefault(project_of(t["tile"]), set()).update(
                    [t["date"]] if t["date"] else [])
            proj_txt = "; ".join(k + (f" (published {', '.join(sorted(v))})" if v else "")
                                 for k, v in sorted(projects.items()))
            lines.append(f"- {LABEL[p][0]}, native cell size {LABEL[p][1]}: "
                         f"{pct:.0f}% of the AOI. Source: {proj_txt}")
            names.append(LABEL[p][0].replace(" DEM", ""))
        head = ("USGS DEM data used: " + " + ".join(LABEL[p][0] for p in used) + ".")
        if len(used) > 1:
            head = ("MIXED RESOLUTION. " + head + " The areas filled from coarser "
                    "data have much less detail than the rest of the DEM.")
        elif used and used[0] != "1m":
            head += (f" This is NOT lidar-resolution data: real detail is "
                     f"{LABEL[used[0]][1]}, even though the output grid is finer.")
        text = [head, ""] + lines
        coarse = [p for p in used if p != "1m"]
        if coarse:
            text.append(f"- Output cells are {res:g} {unit}, resampled bilinearly. "
                        f"Cells from the {LABEL[coarse[0]][0]} look finer than the "
                        f"data really is, so contours there are interpolated.")
        else:
            text.append(f"- Output cells are {res:g} {unit}, resampled bilinearly.")
        if gap:
            text.append(f"- {100.0 * gap / max(n_aoi, 1):.1f}% of the AOI has no "
                        "USGS elevation data (left as nodata).")
        text.append(f"- CRS {crs.authid()}; elevations NAVD88 in {z_units}.")
        detail = ["Tiles:"]
        for p in used:
            for t in found[p]:
                detail.append(f"{t['tile']}  {t['date'] or ''}\n  data: {t['url']}"
                              f"\n  metadata: {meta_url(t['url'], p)}")
        layer = "USGS DEM - " + (" + ".join(names) if names else "no data")
        if len(used) > 1:
            layer += " (MIXED)"
        return "\n".join(text), "\n".join(detail), layer

    def postProcessAlgorithm(self, context, feedback):
        # runs on the main thread, so a dialog is safe here
        if getattr(self, "_show", False) and getattr(self, "_summary", None):
            try:
                from qgis.utils import iface
            except ImportError:
                iface = None
            if iface is not None and iface.mainWindow() is not None:
                from qgis.PyQt.QtWidgets import QMessageBox
                summary, detail = self._summary
                box = QMessageBox(iface.mainWindow())
                mixed = "MIXED RESOLUTION" in summary
                box.setIcon(QMessageBox.Warning if mixed else QMessageBox.Information)
                box.setWindowTitle("USGS DEM: data source")
                box.setText(summary)
                box.setDetailedText(detail)
                box.exec_()
        return {}
