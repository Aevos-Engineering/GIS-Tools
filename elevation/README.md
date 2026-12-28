# Elevation (DEM + Contours) + Aerial: DRCOG / USGS

One QGIS Processing tool that replaces the separate DRCOG and USGS tools.
Install: Processing Toolbox > Python icon > Add Script to Toolbox... > `elevation_qgis.py`.
It appears under **Scripts > ELEVATION**.

## Data source
| Choice | What happens |
|---|---|
| Best available (default) | DRCOG 2020 lidar 2 ft if it covers the whole AOI + buffer, otherwise USGS 1 m |
| DRCOG 2020 lidar 2 ft only | DRCOG; error if the AOI is outside DRCOG |
| USGS 1 m lidar only | USGS 3DEP 1 m |

If DRCOG covers only part of the AOI, the tool stops and asks:
USGS 1 m for the whole AOI (default for Best available), DRCOG 2 ft + USGS 1 m for
the rest (flagged MIXED), DRCOG only with the rest blank, or Cancel.
Coverage is checked against where DRCOG really has data (tiles at the edge of
DRCOG's region are downloaded to the cache and checked).

## USGS 10 m
USGS 1/3 arc-second (~10 m) is never a menu choice. If lidar does not cover part of
the AOI, the tool stops with an accuracy warning and asks again; No (leave gaps
blank) or Cancel is the default. Batch, model and Python runs (no window) never use
10 m. Any 10 m use is flagged WARNING / NOT lidar in the summary, README and layer name.

## Pop-ups
1. Before downloading: what was selected (source, % coverage, CRS, grid, buffer,
   contours, aerial) with Run / Cancel. Can be turned off with "Show the selected
   data source and ask before downloading".
2. When finished: what data actually went into the DEM (also in
   `{prefix}_ft_README.txt`, the GeoTIFF metadata and the DEM layer name).

## Outputs (unchanged naming)
`{prefix}_ft.tif` (RAW DEM, NAVD88 ftUS), `{prefix}_1ftcontours.shp`,
`{prefix}_1ftcontours_smooth.shp`, `{prefix}_ft_README.txt`, optional
`{prefix}_aerial{year}.tif`. Styles, smoothing defaults (4 ft / 70 ft) and layer
order are the same as the DRCOG tool.

CRS: DRCOG runs stay on DRCOG's native state plane grid. USGS-only runs use the AOI
layer's CRS if it is in feet, otherwise the NAD83(2011) State Plane feet zone.

Tested headless in QGIS 3.34: DRCOG output matches the old DRCOG tool pixel for pixel.

## Repository layout
- `elevation_qgis.py`: the combined tool (use this one).
- `legacy/drcog/drcog_elevation_aerial_qgis.py`, `legacy/usgs/usgs_dem_qgis.py`: the earlier separate DRCOG and USGS tools, kept until the combined tool replaces them.
- `../styles/`: the office QML layer files. The tools already have these built in; the files are here for reference or overrides.
