module

public import DiskCovering.N27.Upper.Ranges.Block009
meta import DiskCovering.N27.Upper.Ranges.Block009
public import DiskCovering.N27.Upper.RangeData.Block010
meta import DiskCovering.N27.Upper.RangeData.Block010

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block010

def rows : Array IntervalCheckRow.Row := #[
  .neg b1279 b1280,
  .add b1278 b1280 b1281,
  .add b189 b1055 b1282,
  .add b201 b1057 b1283,
  .mul b1056 b1283 b1284,
  .mul b1058 b1282 b1285,
  .neg b1285 b1286,
  .add b1284 b1286 b1287,
  .add b278 b1055 b1288,
  .add b280 b1057 b1289,
  .mul b1288 b1058 b1290,
  .mul b1289 b1056 b1291,
  .neg b1291 b1292,
  .add b1290 b1292 b1293,
  .mul b1288 b1283 b1294,
  .mul b1289 b1282 b1295,
  .neg b1295 b1296,
  .add b1294 b1296 b1297,
  .add b189 b981 b1298,
  .add b201 b1032 b1299,
  .mul b1031 b1299 b1300,
  .mul b1033 b1298 b1301,
  .neg b1301 b1302,
  .add b1300 b1302 b1303,
  .neg b189 b1304,
  .add b278 b1304 b1305,
  .neg b201 b1306,
  .add b280 b1306 b1307,
  .add b266 b1304 b1308,
  .add b289 b1306 b1309,
  .mul b1305 b1309 b1310,
  .mul b1307 b1308 b1311,
  .neg b1311 b1312,
  .add b1310 b1312 b1313,
  .add b214 b1304 b1314,
  .add b215 b1306 b1315,
  .mul b1305 b1315 b1316,
  .mul b1307 b1314 b1317,
  .neg b1317 b1318,
  .add b1316 b1318 b1319,
  .add b214 b981 b1320,
  .add b215 b1032 b1321,
  .mul b1031 b1321 b1322,
  .mul b1033 b1320 b1323,
  .neg b1323 b1324,
  .add b1322 b1324 b1325,
  .add b214 b1021 b1326,
  .add b215 b1023 b1327,
  .mul b1198 b1327 b1328,
  .mul b1199 b1326 b1329,
  .neg b1329 b1330,
  .add b1328 b1330 b1331,
  .mul b1087 b1327 b1332,
  .mul b1102 b1326 b1333,
  .neg b1333 b1334,
  .add b1332 b1334 b1335,
  .add b214 b1111 b1336,
  .add b215 b1113 b1337,
  .mul b1192 b1337 b1338,
  .mul b1204 b1336 b1339,
  .neg b1339 b1340,
  .add b1338 b1340 b1341,
  .add b288 b1032 b1342,
  .mul b991 b1033 b1343,
  .mul b1342 b1031 b1344,
  .neg b1344 b1345,
  .add b1343 b1345 b1346,
  .mul b991 b1321 b1347,
  .mul b1342 b1320 b1348,
  .neg b1348 b1349,
  .add b1347 b1349 b1350,
  .add b214 b1001 b1351,
  .add b215 b1003 b1352,
  .mul b1011 b1352 b1353,
  .mul b1012 b1351 b1354,
  .neg b1354 b1355,
  .add b1353 b1355 b1356,
  .add b286 b1032 b1357,
  .mul b985 b1342 b1358,
  .mul b1357 b991 b1359,
  .neg b1359 b1360,
  .add b1358 b1360 b1361,
  .mul b985 b1321 b1362,
  .mul b1357 b1320 b1363,
  .neg b1363 b1364,
  .add b1362 b1364 b1365,
  .add b215 b983 b1366,
  .mul b991 b1366 b1367,
  .mul b992 b1320 b1368,
  .neg b1368 b1369,
  .add b1367 b1369 b1370,
  .add b282 b981 b1371,
  .add b285 b1032 b1372,
  .mul b1371 b1357 b1373,
  .mul b1372 b985 b1374,
  .neg b1374 b1375,
  .add b1373 b1375 b1376,
  .mul b1371 b1321 b1377,
  .mul b1372 b1320 b1378,
  .neg b1378 b1379,
  .add b1377 b1379 b1380,
  .add b214 b945 b1381,
  .add b215 b965 b1382,
  .mul b955 b1382 b1383,
  .mul b972 b1381 b1384,
  .neg b1384 b1385,
  .add b1383 b1385 b1386,
  .add b273 b1304 b1387,
  .add b276 b1306 b1388,
  .mul b1387 b1307 b1389,
  .mul b1388 b1305 b1390,
  .neg b1390 b1391,
  .add b1389 b1391 b1392,
  .mul b1387 b1315 b1393,
  .mul b1388 b1314 b1394,
  .neg b1394 b1395,
  .add b1393 b1395 b1396,
  .add b214 b1055 b1397,
  .add b215 b1057 b1398,
  .mul b1288 b1398 b1399,
  .mul b1289 b1397 b1400,
  .neg b1400 b1401,
  .add b1399 b1401 b1402,
  .add b270 b1306 b1403,
  .mul b1308 b1388 b1404,
  .mul b1403 b1387 b1405,
  .neg b1405 b1406,
  .add b1404 b1406 b1407]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block010

theorem range1280 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1280 (u1280 z) :=
  Interval.neg (Block010.row_sound (0 : Fin 128)) (range1279 z hz)

theorem range1281 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1281 (u1281 z) :=
  Interval.add (Block010.row_sound (1 : Fin 128)) (range1278 z hz) (range1280 z hz)

theorem range1282 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1282 (u1282 z) :=
  Interval.add (Block010.row_sound (2 : Fin 128)) (range189 z hz) (range1055 z hz)

theorem range1283 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1283 (u1283 z) :=
  Interval.add (Block010.row_sound (3 : Fin 128)) (range201 z hz) (range1057 z hz)

theorem range1284 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1284 (u1284 z) :=
  Interval.mul (Block010.row_sound (4 : Fin 128)) (range1056 z hz) (range1283 z hz)

theorem range1285 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1285 (u1285 z) :=
  Interval.mul (Block010.row_sound (5 : Fin 128)) (range1058 z hz) (range1282 z hz)

theorem range1286 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1286 (u1286 z) :=
  Interval.neg (Block010.row_sound (6 : Fin 128)) (range1285 z hz)

theorem range1287 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1287 (u1287 z) :=
  Interval.add (Block010.row_sound (7 : Fin 128)) (range1284 z hz) (range1286 z hz)

theorem range1288 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1288 (u1288 z) :=
  Interval.add (Block010.row_sound (8 : Fin 128)) (range278 z hz) (range1055 z hz)

theorem range1289 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1289 (u1289 z) :=
  Interval.add (Block010.row_sound (9 : Fin 128)) (range280 z hz) (range1057 z hz)

theorem range1290 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1290 (u1290 z) :=
  Interval.mul (Block010.row_sound (10 : Fin 128)) (range1288 z hz) (range1058 z hz)

theorem range1291 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1291 (u1291 z) :=
  Interval.mul (Block010.row_sound (11 : Fin 128)) (range1289 z hz) (range1056 z hz)

theorem range1292 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1292 (u1292 z) :=
  Interval.neg (Block010.row_sound (12 : Fin 128)) (range1291 z hz)

theorem range1293 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1293 (u1293 z) :=
  Interval.add (Block010.row_sound (13 : Fin 128)) (range1290 z hz) (range1292 z hz)

theorem range1294 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1294 (u1294 z) :=
  Interval.mul (Block010.row_sound (14 : Fin 128)) (range1288 z hz) (range1283 z hz)

theorem range1295 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1295 (u1295 z) :=
  Interval.mul (Block010.row_sound (15 : Fin 128)) (range1289 z hz) (range1282 z hz)

theorem range1296 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1296 (u1296 z) :=
  Interval.neg (Block010.row_sound (16 : Fin 128)) (range1295 z hz)

theorem range1297 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1297 (u1297 z) :=
  Interval.add (Block010.row_sound (17 : Fin 128)) (range1294 z hz) (range1296 z hz)

theorem range1298 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1298 (u1298 z) :=
  Interval.add (Block010.row_sound (18 : Fin 128)) (range189 z hz) (range981 z hz)

theorem range1299 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1299 (u1299 z) :=
  Interval.add (Block010.row_sound (19 : Fin 128)) (range201 z hz) (range1032 z hz)

theorem range1300 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1300 (u1300 z) :=
  Interval.mul (Block010.row_sound (20 : Fin 128)) (range1031 z hz) (range1299 z hz)

theorem range1301 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1301 (u1301 z) :=
  Interval.mul (Block010.row_sound (21 : Fin 128)) (range1033 z hz) (range1298 z hz)

theorem range1302 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1302 (u1302 z) :=
  Interval.neg (Block010.row_sound (22 : Fin 128)) (range1301 z hz)

theorem range1303 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1303 (u1303 z) :=
  Interval.add (Block010.row_sound (23 : Fin 128)) (range1300 z hz) (range1302 z hz)

theorem range1304 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1304 (u1304 z) :=
  Interval.neg (Block010.row_sound (24 : Fin 128)) (range189 z hz)

theorem range1305 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1305 (u1305 z) :=
  Interval.add (Block010.row_sound (25 : Fin 128)) (range278 z hz) (range1304 z hz)

theorem range1306 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1306 (u1306 z) :=
  Interval.neg (Block010.row_sound (26 : Fin 128)) (range201 z hz)

theorem range1307 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1307 (u1307 z) :=
  Interval.add (Block010.row_sound (27 : Fin 128)) (range280 z hz) (range1306 z hz)

theorem range1308 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1308 (u1308 z) :=
  Interval.add (Block010.row_sound (28 : Fin 128)) (range266 z hz) (range1304 z hz)

theorem range1309 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1309 (u1309 z) :=
  Interval.add (Block010.row_sound (29 : Fin 128)) (range289 z hz) (range1306 z hz)

theorem range1310 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1310 (u1310 z) :=
  Interval.mul (Block010.row_sound (30 : Fin 128)) (range1305 z hz) (range1309 z hz)

theorem range1311 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1311 (u1311 z) :=
  Interval.mul (Block010.row_sound (31 : Fin 128)) (range1307 z hz) (range1308 z hz)

theorem range1312 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1312 (u1312 z) :=
  Interval.neg (Block010.row_sound (32 : Fin 128)) (range1311 z hz)

theorem range1313 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1313 (u1313 z) :=
  Interval.add (Block010.row_sound (33 : Fin 128)) (range1310 z hz) (range1312 z hz)

theorem range1314 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1314 (u1314 z) :=
  Interval.add (Block010.row_sound (34 : Fin 128)) (range214 z hz) (range1304 z hz)

theorem range1315 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1315 (u1315 z) :=
  Interval.add (Block010.row_sound (35 : Fin 128)) (range215 z hz) (range1306 z hz)

theorem range1316 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1316 (u1316 z) :=
  Interval.mul (Block010.row_sound (36 : Fin 128)) (range1305 z hz) (range1315 z hz)

theorem range1317 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1317 (u1317 z) :=
  Interval.mul (Block010.row_sound (37 : Fin 128)) (range1307 z hz) (range1314 z hz)

theorem range1318 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1318 (u1318 z) :=
  Interval.neg (Block010.row_sound (38 : Fin 128)) (range1317 z hz)

theorem range1319 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1319 (u1319 z) :=
  Interval.add (Block010.row_sound (39 : Fin 128)) (range1316 z hz) (range1318 z hz)

theorem range1320 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1320 (u1320 z) :=
  Interval.add (Block010.row_sound (40 : Fin 128)) (range214 z hz) (range981 z hz)

theorem range1321 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1321 (u1321 z) :=
  Interval.add (Block010.row_sound (41 : Fin 128)) (range215 z hz) (range1032 z hz)

theorem range1322 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1322 (u1322 z) :=
  Interval.mul (Block010.row_sound (42 : Fin 128)) (range1031 z hz) (range1321 z hz)

theorem range1323 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1323 (u1323 z) :=
  Interval.mul (Block010.row_sound (43 : Fin 128)) (range1033 z hz) (range1320 z hz)

theorem range1324 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1324 (u1324 z) :=
  Interval.neg (Block010.row_sound (44 : Fin 128)) (range1323 z hz)

theorem range1325 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1325 (u1325 z) :=
  Interval.add (Block010.row_sound (45 : Fin 128)) (range1322 z hz) (range1324 z hz)

theorem range1326 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1326 (u1326 z) :=
  Interval.add (Block010.row_sound (46 : Fin 128)) (range214 z hz) (range1021 z hz)

theorem range1327 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1327 (u1327 z) :=
  Interval.add (Block010.row_sound (47 : Fin 128)) (range215 z hz) (range1023 z hz)

theorem range1328 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1328 (u1328 z) :=
  Interval.mul (Block010.row_sound (48 : Fin 128)) (range1198 z hz) (range1327 z hz)

theorem range1329 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1329 (u1329 z) :=
  Interval.mul (Block010.row_sound (49 : Fin 128)) (range1199 z hz) (range1326 z hz)

theorem range1330 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1330 (u1330 z) :=
  Interval.neg (Block010.row_sound (50 : Fin 128)) (range1329 z hz)

theorem range1331 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1331 (u1331 z) :=
  Interval.add (Block010.row_sound (51 : Fin 128)) (range1328 z hz) (range1330 z hz)

theorem range1332 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1332 (u1332 z) :=
  Interval.mul (Block010.row_sound (52 : Fin 128)) (range1087 z hz) (range1327 z hz)

theorem range1333 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1333 (u1333 z) :=
  Interval.mul (Block010.row_sound (53 : Fin 128)) (range1102 z hz) (range1326 z hz)

theorem range1334 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1334 (u1334 z) :=
  Interval.neg (Block010.row_sound (54 : Fin 128)) (range1333 z hz)

theorem range1335 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1335 (u1335 z) :=
  Interval.add (Block010.row_sound (55 : Fin 128)) (range1332 z hz) (range1334 z hz)

theorem range1336 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1336 (u1336 z) :=
  Interval.add (Block010.row_sound (56 : Fin 128)) (range214 z hz) (range1111 z hz)

theorem range1337 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1337 (u1337 z) :=
  Interval.add (Block010.row_sound (57 : Fin 128)) (range215 z hz) (range1113 z hz)

theorem range1338 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1338 (u1338 z) :=
  Interval.mul (Block010.row_sound (58 : Fin 128)) (range1192 z hz) (range1337 z hz)

theorem range1339 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1339 (u1339 z) :=
  Interval.mul (Block010.row_sound (59 : Fin 128)) (range1204 z hz) (range1336 z hz)

theorem range1340 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1340 (u1340 z) :=
  Interval.neg (Block010.row_sound (60 : Fin 128)) (range1339 z hz)

theorem range1341 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1341 (u1341 z) :=
  Interval.add (Block010.row_sound (61 : Fin 128)) (range1338 z hz) (range1340 z hz)

theorem range1342 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1342 (u1342 z) :=
  Interval.add (Block010.row_sound (62 : Fin 128)) (range288 z hz) (range1032 z hz)

theorem range1343 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1343 (u1343 z) :=
  Interval.mul (Block010.row_sound (63 : Fin 128)) (range991 z hz) (range1033 z hz)

theorem range1344 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1344 (u1344 z) :=
  Interval.mul (Block010.row_sound (64 : Fin 128)) (range1342 z hz) (range1031 z hz)

theorem range1345 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1345 (u1345 z) :=
  Interval.neg (Block010.row_sound (65 : Fin 128)) (range1344 z hz)

theorem range1346 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1346 (u1346 z) :=
  Interval.add (Block010.row_sound (66 : Fin 128)) (range1343 z hz) (range1345 z hz)

theorem range1347 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1347 (u1347 z) :=
  Interval.mul (Block010.row_sound (67 : Fin 128)) (range991 z hz) (range1321 z hz)

theorem range1348 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1348 (u1348 z) :=
  Interval.mul (Block010.row_sound (68 : Fin 128)) (range1342 z hz) (range1320 z hz)

theorem range1349 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1349 (u1349 z) :=
  Interval.neg (Block010.row_sound (69 : Fin 128)) (range1348 z hz)

theorem range1350 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1350 (u1350 z) :=
  Interval.add (Block010.row_sound (70 : Fin 128)) (range1347 z hz) (range1349 z hz)

theorem range1351 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1351 (u1351 z) :=
  Interval.add (Block010.row_sound (71 : Fin 128)) (range214 z hz) (range1001 z hz)

theorem range1352 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1352 (u1352 z) :=
  Interval.add (Block010.row_sound (72 : Fin 128)) (range215 z hz) (range1003 z hz)

theorem range1353 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1353 (u1353 z) :=
  Interval.mul (Block010.row_sound (73 : Fin 128)) (range1011 z hz) (range1352 z hz)

theorem range1354 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1354 (u1354 z) :=
  Interval.mul (Block010.row_sound (74 : Fin 128)) (range1012 z hz) (range1351 z hz)

theorem range1355 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1355 (u1355 z) :=
  Interval.neg (Block010.row_sound (75 : Fin 128)) (range1354 z hz)

theorem range1356 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1356 (u1356 z) :=
  Interval.add (Block010.row_sound (76 : Fin 128)) (range1353 z hz) (range1355 z hz)

theorem range1357 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1357 (u1357 z) :=
  Interval.add (Block010.row_sound (77 : Fin 128)) (range286 z hz) (range1032 z hz)

theorem range1358 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1358 (u1358 z) :=
  Interval.mul (Block010.row_sound (78 : Fin 128)) (range985 z hz) (range1342 z hz)

theorem range1359 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1359 (u1359 z) :=
  Interval.mul (Block010.row_sound (79 : Fin 128)) (range1357 z hz) (range991 z hz)

theorem range1360 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1360 (u1360 z) :=
  Interval.neg (Block010.row_sound (80 : Fin 128)) (range1359 z hz)

theorem range1361 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1361 (u1361 z) :=
  Interval.add (Block010.row_sound (81 : Fin 128)) (range1358 z hz) (range1360 z hz)

theorem range1362 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1362 (u1362 z) :=
  Interval.mul (Block010.row_sound (82 : Fin 128)) (range985 z hz) (range1321 z hz)

theorem range1363 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1363 (u1363 z) :=
  Interval.mul (Block010.row_sound (83 : Fin 128)) (range1357 z hz) (range1320 z hz)

theorem range1364 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1364 (u1364 z) :=
  Interval.neg (Block010.row_sound (84 : Fin 128)) (range1363 z hz)

theorem range1365 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1365 (u1365 z) :=
  Interval.add (Block010.row_sound (85 : Fin 128)) (range1362 z hz) (range1364 z hz)

theorem range1366 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1366 (u1366 z) :=
  Interval.add (Block010.row_sound (86 : Fin 128)) (range215 z hz) (range983 z hz)

theorem range1367 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1367 (u1367 z) :=
  Interval.mul (Block010.row_sound (87 : Fin 128)) (range991 z hz) (range1366 z hz)

theorem range1368 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1368 (u1368 z) :=
  Interval.mul (Block010.row_sound (88 : Fin 128)) (range992 z hz) (range1320 z hz)

theorem range1369 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1369 (u1369 z) :=
  Interval.neg (Block010.row_sound (89 : Fin 128)) (range1368 z hz)

theorem range1370 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1370 (u1370 z) :=
  Interval.add (Block010.row_sound (90 : Fin 128)) (range1367 z hz) (range1369 z hz)

theorem range1371 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1371 (u1371 z) :=
  Interval.add (Block010.row_sound (91 : Fin 128)) (range282 z hz) (range981 z hz)

theorem range1372 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1372 (u1372 z) :=
  Interval.add (Block010.row_sound (92 : Fin 128)) (range285 z hz) (range1032 z hz)

theorem range1373 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1373 (u1373 z) :=
  Interval.mul (Block010.row_sound (93 : Fin 128)) (range1371 z hz) (range1357 z hz)

theorem range1374 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1374 (u1374 z) :=
  Interval.mul (Block010.row_sound (94 : Fin 128)) (range1372 z hz) (range985 z hz)

theorem range1375 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1375 (u1375 z) :=
  Interval.neg (Block010.row_sound (95 : Fin 128)) (range1374 z hz)

theorem range1376 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1376 (u1376 z) :=
  Interval.add (Block010.row_sound (96 : Fin 128)) (range1373 z hz) (range1375 z hz)

theorem range1377 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1377 (u1377 z) :=
  Interval.mul (Block010.row_sound (97 : Fin 128)) (range1371 z hz) (range1321 z hz)

theorem range1378 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1378 (u1378 z) :=
  Interval.mul (Block010.row_sound (98 : Fin 128)) (range1372 z hz) (range1320 z hz)

theorem range1379 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1379 (u1379 z) :=
  Interval.neg (Block010.row_sound (99 : Fin 128)) (range1378 z hz)

theorem range1380 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1380 (u1380 z) :=
  Interval.add (Block010.row_sound (100 : Fin 128)) (range1377 z hz) (range1379 z hz)

theorem range1381 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1381 (u1381 z) :=
  Interval.add (Block010.row_sound (101 : Fin 128)) (range214 z hz) (range945 z hz)

theorem range1382 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1382 (u1382 z) :=
  Interval.add (Block010.row_sound (102 : Fin 128)) (range215 z hz) (range965 z hz)

theorem range1383 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1383 (u1383 z) :=
  Interval.mul (Block010.row_sound (103 : Fin 128)) (range955 z hz) (range1382 z hz)

theorem range1384 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1384 (u1384 z) :=
  Interval.mul (Block010.row_sound (104 : Fin 128)) (range972 z hz) (range1381 z hz)

theorem range1385 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1385 (u1385 z) :=
  Interval.neg (Block010.row_sound (105 : Fin 128)) (range1384 z hz)

theorem range1386 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1386 (u1386 z) :=
  Interval.add (Block010.row_sound (106 : Fin 128)) (range1383 z hz) (range1385 z hz)

theorem range1387 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1387 (u1387 z) :=
  Interval.add (Block010.row_sound (107 : Fin 128)) (range273 z hz) (range1304 z hz)

theorem range1388 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1388 (u1388 z) :=
  Interval.add (Block010.row_sound (108 : Fin 128)) (range276 z hz) (range1306 z hz)

theorem range1389 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1389 (u1389 z) :=
  Interval.mul (Block010.row_sound (109 : Fin 128)) (range1387 z hz) (range1307 z hz)

theorem range1390 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1390 (u1390 z) :=
  Interval.mul (Block010.row_sound (110 : Fin 128)) (range1388 z hz) (range1305 z hz)

theorem range1391 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1391 (u1391 z) :=
  Interval.neg (Block010.row_sound (111 : Fin 128)) (range1390 z hz)

theorem range1392 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1392 (u1392 z) :=
  Interval.add (Block010.row_sound (112 : Fin 128)) (range1389 z hz) (range1391 z hz)

theorem range1393 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1393 (u1393 z) :=
  Interval.mul (Block010.row_sound (113 : Fin 128)) (range1387 z hz) (range1315 z hz)

theorem range1394 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1394 (u1394 z) :=
  Interval.mul (Block010.row_sound (114 : Fin 128)) (range1388 z hz) (range1314 z hz)

theorem range1395 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1395 (u1395 z) :=
  Interval.neg (Block010.row_sound (115 : Fin 128)) (range1394 z hz)

theorem range1396 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1396 (u1396 z) :=
  Interval.add (Block010.row_sound (116 : Fin 128)) (range1393 z hz) (range1395 z hz)

theorem range1397 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1397 (u1397 z) :=
  Interval.add (Block010.row_sound (117 : Fin 128)) (range214 z hz) (range1055 z hz)

theorem range1398 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1398 (u1398 z) :=
  Interval.add (Block010.row_sound (118 : Fin 128)) (range215 z hz) (range1057 z hz)

theorem range1399 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1399 (u1399 z) :=
  Interval.mul (Block010.row_sound (119 : Fin 128)) (range1288 z hz) (range1398 z hz)

theorem range1400 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1400 (u1400 z) :=
  Interval.mul (Block010.row_sound (120 : Fin 128)) (range1289 z hz) (range1397 z hz)

theorem range1401 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1401 (u1401 z) :=
  Interval.neg (Block010.row_sound (121 : Fin 128)) (range1400 z hz)

theorem range1402 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1402 (u1402 z) :=
  Interval.add (Block010.row_sound (122 : Fin 128)) (range1399 z hz) (range1401 z hz)

theorem range1403 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1403 (u1403 z) :=
  Interval.add (Block010.row_sound (123 : Fin 128)) (range270 z hz) (range1306 z hz)

theorem range1404 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1404 (u1404 z) :=
  Interval.mul (Block010.row_sound (124 : Fin 128)) (range1308 z hz) (range1388 z hz)

theorem range1405 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1405 (u1405 z) :=
  Interval.mul (Block010.row_sound (125 : Fin 128)) (range1403 z hz) (range1387 z hz)

theorem range1406 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1406 (u1406 z) :=
  Interval.neg (Block010.row_sound (126 : Fin 128)) (range1405 z hz)

theorem range1407 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1407 (u1407 z) :=
  Interval.add (Block010.row_sound (127 : Fin 128)) (range1404 z hz) (range1406 z hz)

end DiskCovering.N27.Upper.Circuit
