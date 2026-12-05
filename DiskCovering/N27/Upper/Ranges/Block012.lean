module

public import DiskCovering.N27.Upper.Ranges.Block011
meta import DiskCovering.N27.Upper.Ranges.Block011
public import DiskCovering.N27.Upper.RangeData.Block012
meta import DiskCovering.N27.Upper.RangeData.Block012

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block012

def rows : Array IntervalCheckRow.Row := #[
  .add b200 b965 b1536,
  .mul b1439 b1536 b1537,
  .mul b1440 b1439 b1538,
  .neg b1538 b1539,
  .add b1537 b1539 b1540,
  .add b266 b1417 b1541,
  .add b270 b1419 b1542,
  .mul b1541 b1488 b1543,
  .mul b1542 b1487 b1544,
  .neg b1544 b1545,
  .add b1543 b1545 b1546,
  .mul b1541 b1493 b1547,
  .mul b1542 b1427 b1548,
  .neg b1548 b1549,
  .add b1547 b1549 b1550,
  .add b200 b1080 b1551,
  .mul b1049 b1551 b1552,
  .mul b1273 b1481 b1553,
  .neg b1553 b1554,
  .add b1552 b1554 b1555,
  .add b189 b1417 b1556,
  .add b201 b1419 b1557,
  .mul b1556 b1542 b1558,
  .mul b1557 b1541 b1559,
  .neg b1559 b1560,
  .add b1558 b1560 b1561,
  .mul b1556 b1493 b1562,
  .mul b1557 b1427 b1563,
  .neg b1563 b1564,
  .add b1562 b1564 b1565,
  .add b195 b1304 b1566,
  .add b200 b1306 b1567,
  .mul b1308 b1567 b1568,
  .mul b1403 b1566 b1569,
  .neg b1569 b1570,
  .add b1568 b1570 b1571,
  .add b189 b1517 b1572,
  .neg b200 b1573,
  .add b201 b1573 b1574,
  .add b266 b1517 b1575,
  .add b270 b1573 b1576,
  .mul b1572 b1576 b1577,
  .mul b1574 b1575 b1578,
  .neg b1578 b1579,
  .add b1577 b1579 b1580,
  .add b210 b1517 b1581,
  .add b213 b1573 b1582,
  .mul b1572 b1582 b1583,
  .mul b1574 b1581 b1584,
  .neg b1584 b1585,
  .add b1583 b1585 b1586,
  .add b210 b1304 b1587,
  .add b213 b1306 b1588,
  .mul b1308 b1588 b1589,
  .mul b1403 b1587 b1590,
  .neg b1590 b1591,
  .add b1589 b1591 b1592,
  .add b210 b1021 b1593,
  .add b213 b1080 b1594,
  .mul b1481 b1594 b1595,
  .mul b1551 b1593 b1596,
  .neg b1596 b1597,
  .add b1595 b1597 b1598,
  .add b215 b1573 b1599,
  .mul b1518 b1574 b1600,
  .mul b1599 b1572 b1601,
  .neg b1601 b1602,
  .add b1600 b1602 b1603,
  .mul b1518 b1582 b1604,
  .mul b1599 b1581 b1605,
  .neg b1605 b1606,
  .add b1604 b1606 b1607,
  .add b210 b1417 b1608,
  .add b213 b1419 b1609,
  .mul b1556 b1609 b1610,
  .mul b1557 b1608 b1611,
  .neg b1611 b1612,
  .add b1610 b1612 b1613,
  .add b196 b1573 b1614,
  .mul b1521 b1599 b1615,
  .mul b1614 b1518 b1616,
  .neg b1616 b1617,
  .add b1615 b1617 b1618,
  .mul b1521 b1582 b1619,
  .mul b1614 b1581 b1620,
  .neg b1620 b1621,
  .add b1619 b1621 b1622,
  .add b213 b1519 b1623,
  .mul b1518 b1623 b1624,
  .mul b1520 b1581 b1625,
  .neg b1625 b1626,
  .add b1624 b1626 b1627,
  .mul b1049 b1594 b1628,
  .mul b1273 b1593 b1629,
  .neg b1629 b1630,
  .add b1628 b1630 b1631,
  .add b210 b1055 b1632,
  .add b213 b1057 b1633,
  .mul b1498 b1633 b1634,
  .mul b1499 b1632 b1635,
  .neg b1635 b1636,
  .add b1634 b1636 b1637,
  .mul b1288 b1633 b1638,
  .mul b1289 b1632 b1639,
  .neg b1639 b1640,
  .add b1638 b1640 b1641,
  .add b210 b981 b1642,
  .add b213 b1032 b1643,
  .mul b1433 b1643 b1644,
  .mul b1504 b1642 b1645,
  .neg b1645 b1646,
  .add b1644 b1646 b1647,
  .mul b1371 b1643 b1648,
  .mul b1445 b1642 b1649,
  .neg b1649 b1650,
  .add b1648 b1650 b1651,
  .add b210 b945 b1652,
  .add b213 b947 b1653,
  .mul b1439 b1653 b1654,
  .mul b1529 b1652 b1655,
  .neg b1655 b1656,
  .add b1654 b1656 b1657,
  .add b258 b1304 b1658,
  .add b262 b1306 b1659,
  .mul b1658 b1403 b1660,
  .mul b1659 b1308 b1661,
  .neg b1661 b1662,
  .add b1660 b1662 b1663]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block012

theorem range1536 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1536 (u1536 z) :=
  Interval.add (Block012.row_sound (0 : Fin 128)) (range200 z hz) (range965 z hz)

theorem range1537 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1537 (u1537 z) :=
  Interval.mul (Block012.row_sound (1 : Fin 128)) (range1439 z hz) (range1536 z hz)

theorem range1538 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1538 (u1538 z) :=
  Interval.mul (Block012.row_sound (2 : Fin 128)) (range1440 z hz) (range1439 z hz)

theorem range1539 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1539 (u1539 z) :=
  Interval.neg (Block012.row_sound (3 : Fin 128)) (range1538 z hz)

theorem range1540 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1540 (u1540 z) :=
  Interval.add (Block012.row_sound (4 : Fin 128)) (range1537 z hz) (range1539 z hz)

theorem range1541 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1541 (u1541 z) :=
  Interval.add (Block012.row_sound (5 : Fin 128)) (range266 z hz) (range1417 z hz)

theorem range1542 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1542 (u1542 z) :=
  Interval.add (Block012.row_sound (6 : Fin 128)) (range270 z hz) (range1419 z hz)

theorem range1543 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1543 (u1543 z) :=
  Interval.mul (Block012.row_sound (7 : Fin 128)) (range1541 z hz) (range1488 z hz)

theorem range1544 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1544 (u1544 z) :=
  Interval.mul (Block012.row_sound (8 : Fin 128)) (range1542 z hz) (range1487 z hz)

theorem range1545 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1545 (u1545 z) :=
  Interval.neg (Block012.row_sound (9 : Fin 128)) (range1544 z hz)

theorem range1546 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1546 (u1546 z) :=
  Interval.add (Block012.row_sound (10 : Fin 128)) (range1543 z hz) (range1545 z hz)

theorem range1547 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1547 (u1547 z) :=
  Interval.mul (Block012.row_sound (11 : Fin 128)) (range1541 z hz) (range1493 z hz)

theorem range1548 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1548 (u1548 z) :=
  Interval.mul (Block012.row_sound (12 : Fin 128)) (range1542 z hz) (range1427 z hz)

theorem range1549 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1549 (u1549 z) :=
  Interval.neg (Block012.row_sound (13 : Fin 128)) (range1548 z hz)

theorem range1550 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1550 (u1550 z) :=
  Interval.add (Block012.row_sound (14 : Fin 128)) (range1547 z hz) (range1549 z hz)

theorem range1551 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1551 (u1551 z) :=
  Interval.add (Block012.row_sound (15 : Fin 128)) (range200 z hz) (range1080 z hz)

theorem range1552 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1552 (u1552 z) :=
  Interval.mul (Block012.row_sound (16 : Fin 128)) (range1049 z hz) (range1551 z hz)

theorem range1553 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1553 (u1553 z) :=
  Interval.mul (Block012.row_sound (17 : Fin 128)) (range1273 z hz) (range1481 z hz)

theorem range1554 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1554 (u1554 z) :=
  Interval.neg (Block012.row_sound (18 : Fin 128)) (range1553 z hz)

theorem range1555 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1555 (u1555 z) :=
  Interval.add (Block012.row_sound (19 : Fin 128)) (range1552 z hz) (range1554 z hz)

theorem range1556 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1556 (u1556 z) :=
  Interval.add (Block012.row_sound (20 : Fin 128)) (range189 z hz) (range1417 z hz)

theorem range1557 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1557 (u1557 z) :=
  Interval.add (Block012.row_sound (21 : Fin 128)) (range201 z hz) (range1419 z hz)

theorem range1558 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1558 (u1558 z) :=
  Interval.mul (Block012.row_sound (22 : Fin 128)) (range1556 z hz) (range1542 z hz)

theorem range1559 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1559 (u1559 z) :=
  Interval.mul (Block012.row_sound (23 : Fin 128)) (range1557 z hz) (range1541 z hz)

theorem range1560 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1560 (u1560 z) :=
  Interval.neg (Block012.row_sound (24 : Fin 128)) (range1559 z hz)

theorem range1561 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1561 (u1561 z) :=
  Interval.add (Block012.row_sound (25 : Fin 128)) (range1558 z hz) (range1560 z hz)

theorem range1562 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1562 (u1562 z) :=
  Interval.mul (Block012.row_sound (26 : Fin 128)) (range1556 z hz) (range1493 z hz)

theorem range1563 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1563 (u1563 z) :=
  Interval.mul (Block012.row_sound (27 : Fin 128)) (range1557 z hz) (range1427 z hz)

theorem range1564 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1564 (u1564 z) :=
  Interval.neg (Block012.row_sound (28 : Fin 128)) (range1563 z hz)

theorem range1565 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1565 (u1565 z) :=
  Interval.add (Block012.row_sound (29 : Fin 128)) (range1562 z hz) (range1564 z hz)

theorem range1566 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1566 (u1566 z) :=
  Interval.add (Block012.row_sound (30 : Fin 128)) (range195 z hz) (range1304 z hz)

theorem range1567 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1567 (u1567 z) :=
  Interval.add (Block012.row_sound (31 : Fin 128)) (range200 z hz) (range1306 z hz)

theorem range1568 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1568 (u1568 z) :=
  Interval.mul (Block012.row_sound (32 : Fin 128)) (range1308 z hz) (range1567 z hz)

theorem range1569 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1569 (u1569 z) :=
  Interval.mul (Block012.row_sound (33 : Fin 128)) (range1403 z hz) (range1566 z hz)

theorem range1570 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1570 (u1570 z) :=
  Interval.neg (Block012.row_sound (34 : Fin 128)) (range1569 z hz)

theorem range1571 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1571 (u1571 z) :=
  Interval.add (Block012.row_sound (35 : Fin 128)) (range1568 z hz) (range1570 z hz)

theorem range1572 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1572 (u1572 z) :=
  Interval.add (Block012.row_sound (36 : Fin 128)) (range189 z hz) (range1517 z hz)

theorem range1573 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1573 (u1573 z) :=
  Interval.neg (Block012.row_sound (37 : Fin 128)) (range200 z hz)

theorem range1574 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1574 (u1574 z) :=
  Interval.add (Block012.row_sound (38 : Fin 128)) (range201 z hz) (range1573 z hz)

theorem range1575 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1575 (u1575 z) :=
  Interval.add (Block012.row_sound (39 : Fin 128)) (range266 z hz) (range1517 z hz)

theorem range1576 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1576 (u1576 z) :=
  Interval.add (Block012.row_sound (40 : Fin 128)) (range270 z hz) (range1573 z hz)

theorem range1577 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1577 (u1577 z) :=
  Interval.mul (Block012.row_sound (41 : Fin 128)) (range1572 z hz) (range1576 z hz)

theorem range1578 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1578 (u1578 z) :=
  Interval.mul (Block012.row_sound (42 : Fin 128)) (range1574 z hz) (range1575 z hz)

theorem range1579 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1579 (u1579 z) :=
  Interval.neg (Block012.row_sound (43 : Fin 128)) (range1578 z hz)

theorem range1580 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1580 (u1580 z) :=
  Interval.add (Block012.row_sound (44 : Fin 128)) (range1577 z hz) (range1579 z hz)

theorem range1581 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1581 (u1581 z) :=
  Interval.add (Block012.row_sound (45 : Fin 128)) (range210 z hz) (range1517 z hz)

theorem range1582 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1582 (u1582 z) :=
  Interval.add (Block012.row_sound (46 : Fin 128)) (range213 z hz) (range1573 z hz)

theorem range1583 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1583 (u1583 z) :=
  Interval.mul (Block012.row_sound (47 : Fin 128)) (range1572 z hz) (range1582 z hz)

theorem range1584 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1584 (u1584 z) :=
  Interval.mul (Block012.row_sound (48 : Fin 128)) (range1574 z hz) (range1581 z hz)

theorem range1585 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1585 (u1585 z) :=
  Interval.neg (Block012.row_sound (49 : Fin 128)) (range1584 z hz)

theorem range1586 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1586 (u1586 z) :=
  Interval.add (Block012.row_sound (50 : Fin 128)) (range1583 z hz) (range1585 z hz)

theorem range1587 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1587 (u1587 z) :=
  Interval.add (Block012.row_sound (51 : Fin 128)) (range210 z hz) (range1304 z hz)

theorem range1588 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1588 (u1588 z) :=
  Interval.add (Block012.row_sound (52 : Fin 128)) (range213 z hz) (range1306 z hz)

theorem range1589 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1589 (u1589 z) :=
  Interval.mul (Block012.row_sound (53 : Fin 128)) (range1308 z hz) (range1588 z hz)

theorem range1590 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1590 (u1590 z) :=
  Interval.mul (Block012.row_sound (54 : Fin 128)) (range1403 z hz) (range1587 z hz)

theorem range1591 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1591 (u1591 z) :=
  Interval.neg (Block012.row_sound (55 : Fin 128)) (range1590 z hz)

theorem range1592 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1592 (u1592 z) :=
  Interval.add (Block012.row_sound (56 : Fin 128)) (range1589 z hz) (range1591 z hz)

theorem range1593 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1593 (u1593 z) :=
  Interval.add (Block012.row_sound (57 : Fin 128)) (range210 z hz) (range1021 z hz)

theorem range1594 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1594 (u1594 z) :=
  Interval.add (Block012.row_sound (58 : Fin 128)) (range213 z hz) (range1080 z hz)

theorem range1595 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1595 (u1595 z) :=
  Interval.mul (Block012.row_sound (59 : Fin 128)) (range1481 z hz) (range1594 z hz)

theorem range1596 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1596 (u1596 z) :=
  Interval.mul (Block012.row_sound (60 : Fin 128)) (range1551 z hz) (range1593 z hz)

theorem range1597 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1597 (u1597 z) :=
  Interval.neg (Block012.row_sound (61 : Fin 128)) (range1596 z hz)

theorem range1598 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1598 (u1598 z) :=
  Interval.add (Block012.row_sound (62 : Fin 128)) (range1595 z hz) (range1597 z hz)

theorem range1599 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1599 (u1599 z) :=
  Interval.add (Block012.row_sound (63 : Fin 128)) (range215 z hz) (range1573 z hz)

theorem range1600 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1600 (u1600 z) :=
  Interval.mul (Block012.row_sound (64 : Fin 128)) (range1518 z hz) (range1574 z hz)

theorem range1601 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1601 (u1601 z) :=
  Interval.mul (Block012.row_sound (65 : Fin 128)) (range1599 z hz) (range1572 z hz)

theorem range1602 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1602 (u1602 z) :=
  Interval.neg (Block012.row_sound (66 : Fin 128)) (range1601 z hz)

theorem range1603 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1603 (u1603 z) :=
  Interval.add (Block012.row_sound (67 : Fin 128)) (range1600 z hz) (range1602 z hz)

theorem range1604 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1604 (u1604 z) :=
  Interval.mul (Block012.row_sound (68 : Fin 128)) (range1518 z hz) (range1582 z hz)

theorem range1605 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1605 (u1605 z) :=
  Interval.mul (Block012.row_sound (69 : Fin 128)) (range1599 z hz) (range1581 z hz)

theorem range1606 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1606 (u1606 z) :=
  Interval.neg (Block012.row_sound (70 : Fin 128)) (range1605 z hz)

theorem range1607 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1607 (u1607 z) :=
  Interval.add (Block012.row_sound (71 : Fin 128)) (range1604 z hz) (range1606 z hz)

theorem range1608 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1608 (u1608 z) :=
  Interval.add (Block012.row_sound (72 : Fin 128)) (range210 z hz) (range1417 z hz)

theorem range1609 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1609 (u1609 z) :=
  Interval.add (Block012.row_sound (73 : Fin 128)) (range213 z hz) (range1419 z hz)

theorem range1610 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1610 (u1610 z) :=
  Interval.mul (Block012.row_sound (74 : Fin 128)) (range1556 z hz) (range1609 z hz)

theorem range1611 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1611 (u1611 z) :=
  Interval.mul (Block012.row_sound (75 : Fin 128)) (range1557 z hz) (range1608 z hz)

theorem range1612 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1612 (u1612 z) :=
  Interval.neg (Block012.row_sound (76 : Fin 128)) (range1611 z hz)

theorem range1613 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1613 (u1613 z) :=
  Interval.add (Block012.row_sound (77 : Fin 128)) (range1610 z hz) (range1612 z hz)

theorem range1614 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1614 (u1614 z) :=
  Interval.add (Block012.row_sound (78 : Fin 128)) (range196 z hz) (range1573 z hz)

theorem range1615 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1615 (u1615 z) :=
  Interval.mul (Block012.row_sound (79 : Fin 128)) (range1521 z hz) (range1599 z hz)

theorem range1616 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1616 (u1616 z) :=
  Interval.mul (Block012.row_sound (80 : Fin 128)) (range1614 z hz) (range1518 z hz)

theorem range1617 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1617 (u1617 z) :=
  Interval.neg (Block012.row_sound (81 : Fin 128)) (range1616 z hz)

theorem range1618 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1618 (u1618 z) :=
  Interval.add (Block012.row_sound (82 : Fin 128)) (range1615 z hz) (range1617 z hz)

theorem range1619 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1619 (u1619 z) :=
  Interval.mul (Block012.row_sound (83 : Fin 128)) (range1521 z hz) (range1582 z hz)

theorem range1620 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1620 (u1620 z) :=
  Interval.mul (Block012.row_sound (84 : Fin 128)) (range1614 z hz) (range1581 z hz)

theorem range1621 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1621 (u1621 z) :=
  Interval.neg (Block012.row_sound (85 : Fin 128)) (range1620 z hz)

theorem range1622 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1622 (u1622 z) :=
  Interval.add (Block012.row_sound (86 : Fin 128)) (range1619 z hz) (range1621 z hz)

theorem range1623 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1623 (u1623 z) :=
  Interval.add (Block012.row_sound (87 : Fin 128)) (range213 z hz) (range1519 z hz)

theorem range1624 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1624 (u1624 z) :=
  Interval.mul (Block012.row_sound (88 : Fin 128)) (range1518 z hz) (range1623 z hz)

theorem range1625 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1625 (u1625 z) :=
  Interval.mul (Block012.row_sound (89 : Fin 128)) (range1520 z hz) (range1581 z hz)

theorem range1626 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1626 (u1626 z) :=
  Interval.neg (Block012.row_sound (90 : Fin 128)) (range1625 z hz)

theorem range1627 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1627 (u1627 z) :=
  Interval.add (Block012.row_sound (91 : Fin 128)) (range1624 z hz) (range1626 z hz)

theorem range1628 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1628 (u1628 z) :=
  Interval.mul (Block012.row_sound (92 : Fin 128)) (range1049 z hz) (range1594 z hz)

theorem range1629 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1629 (u1629 z) :=
  Interval.mul (Block012.row_sound (93 : Fin 128)) (range1273 z hz) (range1593 z hz)

theorem range1630 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1630 (u1630 z) :=
  Interval.neg (Block012.row_sound (94 : Fin 128)) (range1629 z hz)

theorem range1631 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1631 (u1631 z) :=
  Interval.add (Block012.row_sound (95 : Fin 128)) (range1628 z hz) (range1630 z hz)

theorem range1632 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1632 (u1632 z) :=
  Interval.add (Block012.row_sound (96 : Fin 128)) (range210 z hz) (range1055 z hz)

theorem range1633 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1633 (u1633 z) :=
  Interval.add (Block012.row_sound (97 : Fin 128)) (range213 z hz) (range1057 z hz)

theorem range1634 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1634 (u1634 z) :=
  Interval.mul (Block012.row_sound (98 : Fin 128)) (range1498 z hz) (range1633 z hz)

theorem range1635 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1635 (u1635 z) :=
  Interval.mul (Block012.row_sound (99 : Fin 128)) (range1499 z hz) (range1632 z hz)

theorem range1636 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1636 (u1636 z) :=
  Interval.neg (Block012.row_sound (100 : Fin 128)) (range1635 z hz)

theorem range1637 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1637 (u1637 z) :=
  Interval.add (Block012.row_sound (101 : Fin 128)) (range1634 z hz) (range1636 z hz)

theorem range1638 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1638 (u1638 z) :=
  Interval.mul (Block012.row_sound (102 : Fin 128)) (range1288 z hz) (range1633 z hz)

theorem range1639 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1639 (u1639 z) :=
  Interval.mul (Block012.row_sound (103 : Fin 128)) (range1289 z hz) (range1632 z hz)

theorem range1640 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1640 (u1640 z) :=
  Interval.neg (Block012.row_sound (104 : Fin 128)) (range1639 z hz)

theorem range1641 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1641 (u1641 z) :=
  Interval.add (Block012.row_sound (105 : Fin 128)) (range1638 z hz) (range1640 z hz)

theorem range1642 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1642 (u1642 z) :=
  Interval.add (Block012.row_sound (106 : Fin 128)) (range210 z hz) (range981 z hz)

theorem range1643 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1643 (u1643 z) :=
  Interval.add (Block012.row_sound (107 : Fin 128)) (range213 z hz) (range1032 z hz)

theorem range1644 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1644 (u1644 z) :=
  Interval.mul (Block012.row_sound (108 : Fin 128)) (range1433 z hz) (range1643 z hz)

theorem range1645 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1645 (u1645 z) :=
  Interval.mul (Block012.row_sound (109 : Fin 128)) (range1504 z hz) (range1642 z hz)

theorem range1646 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1646 (u1646 z) :=
  Interval.neg (Block012.row_sound (110 : Fin 128)) (range1645 z hz)

theorem range1647 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1647 (u1647 z) :=
  Interval.add (Block012.row_sound (111 : Fin 128)) (range1644 z hz) (range1646 z hz)

theorem range1648 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1648 (u1648 z) :=
  Interval.mul (Block012.row_sound (112 : Fin 128)) (range1371 z hz) (range1643 z hz)

theorem range1649 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1649 (u1649 z) :=
  Interval.mul (Block012.row_sound (113 : Fin 128)) (range1445 z hz) (range1642 z hz)

theorem range1650 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1650 (u1650 z) :=
  Interval.neg (Block012.row_sound (114 : Fin 128)) (range1649 z hz)

theorem range1651 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1651 (u1651 z) :=
  Interval.add (Block012.row_sound (115 : Fin 128)) (range1648 z hz) (range1650 z hz)

theorem range1652 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1652 (u1652 z) :=
  Interval.add (Block012.row_sound (116 : Fin 128)) (range210 z hz) (range945 z hz)

theorem range1653 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1653 (u1653 z) :=
  Interval.add (Block012.row_sound (117 : Fin 128)) (range213 z hz) (range947 z hz)

theorem range1654 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1654 (u1654 z) :=
  Interval.mul (Block012.row_sound (118 : Fin 128)) (range1439 z hz) (range1653 z hz)

theorem range1655 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1655 (u1655 z) :=
  Interval.mul (Block012.row_sound (119 : Fin 128)) (range1529 z hz) (range1652 z hz)

theorem range1656 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1656 (u1656 z) :=
  Interval.neg (Block012.row_sound (120 : Fin 128)) (range1655 z hz)

theorem range1657 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1657 (u1657 z) :=
  Interval.add (Block012.row_sound (121 : Fin 128)) (range1654 z hz) (range1656 z hz)

theorem range1658 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1658 (u1658 z) :=
  Interval.add (Block012.row_sound (122 : Fin 128)) (range258 z hz) (range1304 z hz)

theorem range1659 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1659 (u1659 z) :=
  Interval.add (Block012.row_sound (123 : Fin 128)) (range262 z hz) (range1306 z hz)

theorem range1660 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1660 (u1660 z) :=
  Interval.mul (Block012.row_sound (124 : Fin 128)) (range1658 z hz) (range1403 z hz)

theorem range1661 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1661 (u1661 z) :=
  Interval.mul (Block012.row_sound (125 : Fin 128)) (range1659 z hz) (range1308 z hz)

theorem range1662 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1662 (u1662 z) :=
  Interval.neg (Block012.row_sound (126 : Fin 128)) (range1661 z hz)

theorem range1663 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1663 (u1663 z) :=
  Interval.add (Block012.row_sound (127 : Fin 128)) (range1660 z hz) (range1662 z hz)

end DiskCovering.N27.Upper.Circuit
