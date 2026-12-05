module

public import DiskCovering.N27.Upper.Ranges.Block010
meta import DiskCovering.N27.Upper.Ranges.Block010
public import DiskCovering.N27.Upper.RangeData.Block011
meta import DiskCovering.N27.Upper.RangeData.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block011

def rows : Array IntervalCheckRow.Row := #[
  .mul b1308 b1315 b1408,
  .mul b1403 b1314 b1409,
  .neg b1409 b1410,
  .add b1408 b1410 b1411,
  .add b215 b1080 b1412,
  .mul b1049 b1412 b1413,
  .mul b1273 b1326 b1414,
  .neg b1414 b1415,
  .add b1413 b1415 b1416,
  .neg b214 b1417,
  .add b278 b1417 b1418,
  .neg b215 b1419,
  .add b280 b1419 b1420,
  .add b282 b1417 b1421,
  .add b285 b1419 b1422,
  .mul b1418 b1422 b1423,
  .mul b1420 b1421 b1424,
  .neg b1424 b1425,
  .add b1423 b1425 b1426,
  .add b195 b1417 b1427,
  .add b196 b1419 b1428,
  .mul b1418 b1428 b1429,
  .mul b1420 b1427 b1430,
  .neg b1430 b1431,
  .add b1429 b1431 b1432,
  .add b195 b981 b1433,
  .add b196 b1032 b1434,
  .mul b1371 b1434 b1435,
  .mul b1372 b1433 b1436,
  .neg b1436 b1437,
  .add b1435 b1437 b1438,
  .add b195 b945 b1439,
  .add b196 b965 b1440,
  .mul b1381 b1440 b1441,
  .mul b1382 b1439 b1442,
  .neg b1442 b1443,
  .add b1441 b1443 b1444,
  .add b284 b1032 b1445,
  .mul b1371 b1372 b1446,
  .mul b1445 b1371 b1447,
  .neg b1447 b1448,
  .add b1446 b1448 b1449,
  .mul b1445 b1433 b1450,
  .neg b1450 b1451,
  .add b1435 b1451 b1452,
  .add b196 b947 b1453,
  .mul b946 b1453 b1454,
  .mul b948 b1439 b1455,
  .neg b1455 b1456,
  .add b1454 b1456 b1457,
  .mul b955 b1440 b1458,
  .mul b972 b1439 b1459,
  .neg b1459 b1460,
  .add b1458 b1460 b1461,
  .add b196 b983 b1462,
  .mul b1320 b1462 b1463,
  .mul b1366 b1433 b1464,
  .neg b1464 b1465,
  .add b1463 b1465 b1466,
  .mul b991 b1462 b1467,
  .mul b992 b1433 b1468,
  .neg b1468 b1469,
  .add b1467 b1469 b1470,
  .add b195 b1001 b1471,
  .add b196 b1003 b1472,
  .mul b1351 b1472 b1473,
  .mul b1352 b1471 b1474,
  .neg b1474 b1475,
  .add b1473 b1475 b1476,
  .mul b1011 b1472 b1477,
  .mul b1012 b1471 b1478,
  .neg b1478 b1479,
  .add b1477 b1479 b1480,
  .add b195 b1021 b1481,
  .add b196 b1023 b1482,
  .mul b1326 b1482 b1483,
  .mul b1327 b1481 b1484,
  .neg b1484 b1485,
  .add b1483 b1485 b1486,
  .add b273 b1417 b1487,
  .add b276 b1419 b1488,
  .mul b1487 b1420 b1489,
  .mul b1488 b1418 b1490,
  .neg b1490 b1491,
  .add b1489 b1491 b1492,
  .add b200 b1419 b1493,
  .mul b1487 b1493 b1494,
  .mul b1488 b1427 b1495,
  .neg b1495 b1496,
  .add b1494 b1496 b1497,
  .add b195 b1055 b1498,
  .add b200 b1057 b1499,
  .mul b1288 b1499 b1500,
  .mul b1289 b1498 b1501,
  .neg b1501 b1502,
  .add b1500 b1502 b1503,
  .add b200 b1032 b1504,
  .mul b1320 b1504 b1505,
  .mul b1321 b1433 b1506,
  .neg b1506 b1507,
  .add b1505 b1507 b1508,
  .mul b1433 b1321 b1509,
  .mul b1434 b1320 b1510,
  .neg b1510 b1511,
  .add b1509 b1511 b1512,
  .mul b1433 b1504 b1513,
  .mul b1434 b1433 b1514,
  .neg b1514 b1515,
  .add b1513 b1515 b1516,
  .neg b195 b1517,
  .add b214 b1517 b1518,
  .neg b196 b1519,
  .add b215 b1519 b1520,
  .add b195 b1517 b1521,
  .add b200 b1519 b1522,
  .mul b1518 b1522 b1523,
  .mul b1520 b1521 b1524,
  .neg b1524 b1525,
  .add b1523 b1525 b1526,
  .mul b1371 b1504 b1527,
  .add b1527 b1451 b1528,
  .add b200 b947 b1529,
  .mul b1439 b1529 b1530,
  .mul b1453 b1439 b1531,
  .neg b1531 b1532,
  .add b1530 b1532 b1533,
  .mul b946 b1529 b1534,
  .add b1534 b1456 b1535]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block011

theorem range1408 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1408 (u1408 z) :=
  Interval.mul (Block011.row_sound (0 : Fin 128)) (range1308 z hz) (range1315 z hz)

theorem range1409 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1409 (u1409 z) :=
  Interval.mul (Block011.row_sound (1 : Fin 128)) (range1403 z hz) (range1314 z hz)

theorem range1410 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1410 (u1410 z) :=
  Interval.neg (Block011.row_sound (2 : Fin 128)) (range1409 z hz)

theorem range1411 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1411 (u1411 z) :=
  Interval.add (Block011.row_sound (3 : Fin 128)) (range1408 z hz) (range1410 z hz)

theorem range1412 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1412 (u1412 z) :=
  Interval.add (Block011.row_sound (4 : Fin 128)) (range215 z hz) (range1080 z hz)

theorem range1413 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1413 (u1413 z) :=
  Interval.mul (Block011.row_sound (5 : Fin 128)) (range1049 z hz) (range1412 z hz)

theorem range1414 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1414 (u1414 z) :=
  Interval.mul (Block011.row_sound (6 : Fin 128)) (range1273 z hz) (range1326 z hz)

theorem range1415 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1415 (u1415 z) :=
  Interval.neg (Block011.row_sound (7 : Fin 128)) (range1414 z hz)

theorem range1416 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1416 (u1416 z) :=
  Interval.add (Block011.row_sound (8 : Fin 128)) (range1413 z hz) (range1415 z hz)

theorem range1417 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1417 (u1417 z) :=
  Interval.neg (Block011.row_sound (9 : Fin 128)) (range214 z hz)

theorem range1418 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1418 (u1418 z) :=
  Interval.add (Block011.row_sound (10 : Fin 128)) (range278 z hz) (range1417 z hz)

theorem range1419 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1419 (u1419 z) :=
  Interval.neg (Block011.row_sound (11 : Fin 128)) (range215 z hz)

theorem range1420 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1420 (u1420 z) :=
  Interval.add (Block011.row_sound (12 : Fin 128)) (range280 z hz) (range1419 z hz)

theorem range1421 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1421 (u1421 z) :=
  Interval.add (Block011.row_sound (13 : Fin 128)) (range282 z hz) (range1417 z hz)

theorem range1422 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1422 (u1422 z) :=
  Interval.add (Block011.row_sound (14 : Fin 128)) (range285 z hz) (range1419 z hz)

theorem range1423 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1423 (u1423 z) :=
  Interval.mul (Block011.row_sound (15 : Fin 128)) (range1418 z hz) (range1422 z hz)

theorem range1424 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1424 (u1424 z) :=
  Interval.mul (Block011.row_sound (16 : Fin 128)) (range1420 z hz) (range1421 z hz)

theorem range1425 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1425 (u1425 z) :=
  Interval.neg (Block011.row_sound (17 : Fin 128)) (range1424 z hz)

theorem range1426 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1426 (u1426 z) :=
  Interval.add (Block011.row_sound (18 : Fin 128)) (range1423 z hz) (range1425 z hz)

theorem range1427 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1427 (u1427 z) :=
  Interval.add (Block011.row_sound (19 : Fin 128)) (range195 z hz) (range1417 z hz)

theorem range1428 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1428 (u1428 z) :=
  Interval.add (Block011.row_sound (20 : Fin 128)) (range196 z hz) (range1419 z hz)

theorem range1429 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1429 (u1429 z) :=
  Interval.mul (Block011.row_sound (21 : Fin 128)) (range1418 z hz) (range1428 z hz)

theorem range1430 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1430 (u1430 z) :=
  Interval.mul (Block011.row_sound (22 : Fin 128)) (range1420 z hz) (range1427 z hz)

theorem range1431 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1431 (u1431 z) :=
  Interval.neg (Block011.row_sound (23 : Fin 128)) (range1430 z hz)

theorem range1432 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1432 (u1432 z) :=
  Interval.add (Block011.row_sound (24 : Fin 128)) (range1429 z hz) (range1431 z hz)

theorem range1433 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1433 (u1433 z) :=
  Interval.add (Block011.row_sound (25 : Fin 128)) (range195 z hz) (range981 z hz)

theorem range1434 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1434 (u1434 z) :=
  Interval.add (Block011.row_sound (26 : Fin 128)) (range196 z hz) (range1032 z hz)

theorem range1435 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1435 (u1435 z) :=
  Interval.mul (Block011.row_sound (27 : Fin 128)) (range1371 z hz) (range1434 z hz)

theorem range1436 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1436 (u1436 z) :=
  Interval.mul (Block011.row_sound (28 : Fin 128)) (range1372 z hz) (range1433 z hz)

theorem range1437 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1437 (u1437 z) :=
  Interval.neg (Block011.row_sound (29 : Fin 128)) (range1436 z hz)

theorem range1438 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1438 (u1438 z) :=
  Interval.add (Block011.row_sound (30 : Fin 128)) (range1435 z hz) (range1437 z hz)

theorem range1439 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1439 (u1439 z) :=
  Interval.add (Block011.row_sound (31 : Fin 128)) (range195 z hz) (range945 z hz)

theorem range1440 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1440 (u1440 z) :=
  Interval.add (Block011.row_sound (32 : Fin 128)) (range196 z hz) (range965 z hz)

theorem range1441 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1441 (u1441 z) :=
  Interval.mul (Block011.row_sound (33 : Fin 128)) (range1381 z hz) (range1440 z hz)

theorem range1442 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1442 (u1442 z) :=
  Interval.mul (Block011.row_sound (34 : Fin 128)) (range1382 z hz) (range1439 z hz)

theorem range1443 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1443 (u1443 z) :=
  Interval.neg (Block011.row_sound (35 : Fin 128)) (range1442 z hz)

theorem range1444 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1444 (u1444 z) :=
  Interval.add (Block011.row_sound (36 : Fin 128)) (range1441 z hz) (range1443 z hz)

theorem range1445 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1445 (u1445 z) :=
  Interval.add (Block011.row_sound (37 : Fin 128)) (range284 z hz) (range1032 z hz)

theorem range1446 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1446 (u1446 z) :=
  Interval.mul (Block011.row_sound (38 : Fin 128)) (range1371 z hz) (range1372 z hz)

theorem range1447 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1447 (u1447 z) :=
  Interval.mul (Block011.row_sound (39 : Fin 128)) (range1445 z hz) (range1371 z hz)

theorem range1448 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1448 (u1448 z) :=
  Interval.neg (Block011.row_sound (40 : Fin 128)) (range1447 z hz)

theorem range1449 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1449 (u1449 z) :=
  Interval.add (Block011.row_sound (41 : Fin 128)) (range1446 z hz) (range1448 z hz)

theorem range1450 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1450 (u1450 z) :=
  Interval.mul (Block011.row_sound (42 : Fin 128)) (range1445 z hz) (range1433 z hz)

theorem range1451 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1451 (u1451 z) :=
  Interval.neg (Block011.row_sound (43 : Fin 128)) (range1450 z hz)

theorem range1452 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1452 (u1452 z) :=
  Interval.add (Block011.row_sound (44 : Fin 128)) (range1435 z hz) (range1451 z hz)

theorem range1453 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1453 (u1453 z) :=
  Interval.add (Block011.row_sound (45 : Fin 128)) (range196 z hz) (range947 z hz)

theorem range1454 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1454 (u1454 z) :=
  Interval.mul (Block011.row_sound (46 : Fin 128)) (range946 z hz) (range1453 z hz)

theorem range1455 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1455 (u1455 z) :=
  Interval.mul (Block011.row_sound (47 : Fin 128)) (range948 z hz) (range1439 z hz)

theorem range1456 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1456 (u1456 z) :=
  Interval.neg (Block011.row_sound (48 : Fin 128)) (range1455 z hz)

theorem range1457 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1457 (u1457 z) :=
  Interval.add (Block011.row_sound (49 : Fin 128)) (range1454 z hz) (range1456 z hz)

theorem range1458 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1458 (u1458 z) :=
  Interval.mul (Block011.row_sound (50 : Fin 128)) (range955 z hz) (range1440 z hz)

theorem range1459 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1459 (u1459 z) :=
  Interval.mul (Block011.row_sound (51 : Fin 128)) (range972 z hz) (range1439 z hz)

theorem range1460 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1460 (u1460 z) :=
  Interval.neg (Block011.row_sound (52 : Fin 128)) (range1459 z hz)

theorem range1461 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1461 (u1461 z) :=
  Interval.add (Block011.row_sound (53 : Fin 128)) (range1458 z hz) (range1460 z hz)

theorem range1462 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1462 (u1462 z) :=
  Interval.add (Block011.row_sound (54 : Fin 128)) (range196 z hz) (range983 z hz)

theorem range1463 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1463 (u1463 z) :=
  Interval.mul (Block011.row_sound (55 : Fin 128)) (range1320 z hz) (range1462 z hz)

theorem range1464 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1464 (u1464 z) :=
  Interval.mul (Block011.row_sound (56 : Fin 128)) (range1366 z hz) (range1433 z hz)

theorem range1465 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1465 (u1465 z) :=
  Interval.neg (Block011.row_sound (57 : Fin 128)) (range1464 z hz)

theorem range1466 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1466 (u1466 z) :=
  Interval.add (Block011.row_sound (58 : Fin 128)) (range1463 z hz) (range1465 z hz)

theorem range1467 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1467 (u1467 z) :=
  Interval.mul (Block011.row_sound (59 : Fin 128)) (range991 z hz) (range1462 z hz)

theorem range1468 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1468 (u1468 z) :=
  Interval.mul (Block011.row_sound (60 : Fin 128)) (range992 z hz) (range1433 z hz)

theorem range1469 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1469 (u1469 z) :=
  Interval.neg (Block011.row_sound (61 : Fin 128)) (range1468 z hz)

theorem range1470 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1470 (u1470 z) :=
  Interval.add (Block011.row_sound (62 : Fin 128)) (range1467 z hz) (range1469 z hz)

theorem range1471 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1471 (u1471 z) :=
  Interval.add (Block011.row_sound (63 : Fin 128)) (range195 z hz) (range1001 z hz)

theorem range1472 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1472 (u1472 z) :=
  Interval.add (Block011.row_sound (64 : Fin 128)) (range196 z hz) (range1003 z hz)

theorem range1473 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1473 (u1473 z) :=
  Interval.mul (Block011.row_sound (65 : Fin 128)) (range1351 z hz) (range1472 z hz)

theorem range1474 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1474 (u1474 z) :=
  Interval.mul (Block011.row_sound (66 : Fin 128)) (range1352 z hz) (range1471 z hz)

theorem range1475 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1475 (u1475 z) :=
  Interval.neg (Block011.row_sound (67 : Fin 128)) (range1474 z hz)

theorem range1476 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1476 (u1476 z) :=
  Interval.add (Block011.row_sound (68 : Fin 128)) (range1473 z hz) (range1475 z hz)

theorem range1477 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1477 (u1477 z) :=
  Interval.mul (Block011.row_sound (69 : Fin 128)) (range1011 z hz) (range1472 z hz)

theorem range1478 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1478 (u1478 z) :=
  Interval.mul (Block011.row_sound (70 : Fin 128)) (range1012 z hz) (range1471 z hz)

theorem range1479 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1479 (u1479 z) :=
  Interval.neg (Block011.row_sound (71 : Fin 128)) (range1478 z hz)

theorem range1480 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1480 (u1480 z) :=
  Interval.add (Block011.row_sound (72 : Fin 128)) (range1477 z hz) (range1479 z hz)

theorem range1481 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1481 (u1481 z) :=
  Interval.add (Block011.row_sound (73 : Fin 128)) (range195 z hz) (range1021 z hz)

theorem range1482 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1482 (u1482 z) :=
  Interval.add (Block011.row_sound (74 : Fin 128)) (range196 z hz) (range1023 z hz)

theorem range1483 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1483 (u1483 z) :=
  Interval.mul (Block011.row_sound (75 : Fin 128)) (range1326 z hz) (range1482 z hz)

theorem range1484 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1484 (u1484 z) :=
  Interval.mul (Block011.row_sound (76 : Fin 128)) (range1327 z hz) (range1481 z hz)

theorem range1485 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1485 (u1485 z) :=
  Interval.neg (Block011.row_sound (77 : Fin 128)) (range1484 z hz)

theorem range1486 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1486 (u1486 z) :=
  Interval.add (Block011.row_sound (78 : Fin 128)) (range1483 z hz) (range1485 z hz)

theorem range1487 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1487 (u1487 z) :=
  Interval.add (Block011.row_sound (79 : Fin 128)) (range273 z hz) (range1417 z hz)

theorem range1488 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1488 (u1488 z) :=
  Interval.add (Block011.row_sound (80 : Fin 128)) (range276 z hz) (range1419 z hz)

theorem range1489 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1489 (u1489 z) :=
  Interval.mul (Block011.row_sound (81 : Fin 128)) (range1487 z hz) (range1420 z hz)

theorem range1490 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1490 (u1490 z) :=
  Interval.mul (Block011.row_sound (82 : Fin 128)) (range1488 z hz) (range1418 z hz)

theorem range1491 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1491 (u1491 z) :=
  Interval.neg (Block011.row_sound (83 : Fin 128)) (range1490 z hz)

theorem range1492 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1492 (u1492 z) :=
  Interval.add (Block011.row_sound (84 : Fin 128)) (range1489 z hz) (range1491 z hz)

theorem range1493 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1493 (u1493 z) :=
  Interval.add (Block011.row_sound (85 : Fin 128)) (range200 z hz) (range1419 z hz)

theorem range1494 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1494 (u1494 z) :=
  Interval.mul (Block011.row_sound (86 : Fin 128)) (range1487 z hz) (range1493 z hz)

theorem range1495 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1495 (u1495 z) :=
  Interval.mul (Block011.row_sound (87 : Fin 128)) (range1488 z hz) (range1427 z hz)

theorem range1496 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1496 (u1496 z) :=
  Interval.neg (Block011.row_sound (88 : Fin 128)) (range1495 z hz)

theorem range1497 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1497 (u1497 z) :=
  Interval.add (Block011.row_sound (89 : Fin 128)) (range1494 z hz) (range1496 z hz)

theorem range1498 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1498 (u1498 z) :=
  Interval.add (Block011.row_sound (90 : Fin 128)) (range195 z hz) (range1055 z hz)

theorem range1499 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1499 (u1499 z) :=
  Interval.add (Block011.row_sound (91 : Fin 128)) (range200 z hz) (range1057 z hz)

theorem range1500 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1500 (u1500 z) :=
  Interval.mul (Block011.row_sound (92 : Fin 128)) (range1288 z hz) (range1499 z hz)

theorem range1501 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1501 (u1501 z) :=
  Interval.mul (Block011.row_sound (93 : Fin 128)) (range1289 z hz) (range1498 z hz)

theorem range1502 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1502 (u1502 z) :=
  Interval.neg (Block011.row_sound (94 : Fin 128)) (range1501 z hz)

theorem range1503 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1503 (u1503 z) :=
  Interval.add (Block011.row_sound (95 : Fin 128)) (range1500 z hz) (range1502 z hz)

theorem range1504 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1504 (u1504 z) :=
  Interval.add (Block011.row_sound (96 : Fin 128)) (range200 z hz) (range1032 z hz)

theorem range1505 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1505 (u1505 z) :=
  Interval.mul (Block011.row_sound (97 : Fin 128)) (range1320 z hz) (range1504 z hz)

theorem range1506 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1506 (u1506 z) :=
  Interval.mul (Block011.row_sound (98 : Fin 128)) (range1321 z hz) (range1433 z hz)

theorem range1507 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1507 (u1507 z) :=
  Interval.neg (Block011.row_sound (99 : Fin 128)) (range1506 z hz)

theorem range1508 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1508 (u1508 z) :=
  Interval.add (Block011.row_sound (100 : Fin 128)) (range1505 z hz) (range1507 z hz)

theorem range1509 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1509 (u1509 z) :=
  Interval.mul (Block011.row_sound (101 : Fin 128)) (range1433 z hz) (range1321 z hz)

theorem range1510 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1510 (u1510 z) :=
  Interval.mul (Block011.row_sound (102 : Fin 128)) (range1434 z hz) (range1320 z hz)

theorem range1511 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1511 (u1511 z) :=
  Interval.neg (Block011.row_sound (103 : Fin 128)) (range1510 z hz)

theorem range1512 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1512 (u1512 z) :=
  Interval.add (Block011.row_sound (104 : Fin 128)) (range1509 z hz) (range1511 z hz)

theorem range1513 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1513 (u1513 z) :=
  Interval.mul (Block011.row_sound (105 : Fin 128)) (range1433 z hz) (range1504 z hz)

theorem range1514 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1514 (u1514 z) :=
  Interval.mul (Block011.row_sound (106 : Fin 128)) (range1434 z hz) (range1433 z hz)

theorem range1515 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1515 (u1515 z) :=
  Interval.neg (Block011.row_sound (107 : Fin 128)) (range1514 z hz)

theorem range1516 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1516 (u1516 z) :=
  Interval.add (Block011.row_sound (108 : Fin 128)) (range1513 z hz) (range1515 z hz)

theorem range1517 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1517 (u1517 z) :=
  Interval.neg (Block011.row_sound (109 : Fin 128)) (range195 z hz)

theorem range1518 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1518 (u1518 z) :=
  Interval.add (Block011.row_sound (110 : Fin 128)) (range214 z hz) (range1517 z hz)

theorem range1519 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1519 (u1519 z) :=
  Interval.neg (Block011.row_sound (111 : Fin 128)) (range196 z hz)

theorem range1520 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1520 (u1520 z) :=
  Interval.add (Block011.row_sound (112 : Fin 128)) (range215 z hz) (range1519 z hz)

theorem range1521 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1521 (u1521 z) :=
  Interval.add (Block011.row_sound (113 : Fin 128)) (range195 z hz) (range1517 z hz)

theorem range1522 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1522 (u1522 z) :=
  Interval.add (Block011.row_sound (114 : Fin 128)) (range200 z hz) (range1519 z hz)

theorem range1523 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1523 (u1523 z) :=
  Interval.mul (Block011.row_sound (115 : Fin 128)) (range1518 z hz) (range1522 z hz)

theorem range1524 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1524 (u1524 z) :=
  Interval.mul (Block011.row_sound (116 : Fin 128)) (range1520 z hz) (range1521 z hz)

theorem range1525 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1525 (u1525 z) :=
  Interval.neg (Block011.row_sound (117 : Fin 128)) (range1524 z hz)

theorem range1526 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1526 (u1526 z) :=
  Interval.add (Block011.row_sound (118 : Fin 128)) (range1523 z hz) (range1525 z hz)

theorem range1527 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1527 (u1527 z) :=
  Interval.mul (Block011.row_sound (119 : Fin 128)) (range1371 z hz) (range1504 z hz)

theorem range1528 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1528 (u1528 z) :=
  Interval.add (Block011.row_sound (120 : Fin 128)) (range1527 z hz) (range1451 z hz)

theorem range1529 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1529 (u1529 z) :=
  Interval.add (Block011.row_sound (121 : Fin 128)) (range200 z hz) (range947 z hz)

theorem range1530 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1530 (u1530 z) :=
  Interval.mul (Block011.row_sound (122 : Fin 128)) (range1439 z hz) (range1529 z hz)

theorem range1531 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1531 (u1531 z) :=
  Interval.mul (Block011.row_sound (123 : Fin 128)) (range1453 z hz) (range1439 z hz)

theorem range1532 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1532 (u1532 z) :=
  Interval.neg (Block011.row_sound (124 : Fin 128)) (range1531 z hz)

theorem range1533 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1533 (u1533 z) :=
  Interval.add (Block011.row_sound (125 : Fin 128)) (range1530 z hz) (range1532 z hz)

theorem range1534 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1534 (u1534 z) :=
  Interval.mul (Block011.row_sound (126 : Fin 128)) (range946 z hz) (range1529 z hz)

theorem range1535 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1535 (u1535 z) :=
  Interval.add (Block011.row_sound (127 : Fin 128)) (range1534 z hz) (range1456 z hz)

end DiskCovering.N27.Upper.Circuit
