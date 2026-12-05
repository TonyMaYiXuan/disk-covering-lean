module

public import DiskCovering.N13.Lower.Metric.Partition
public import DiskCovering.N13.Lower.Metric.Physical
meta import DiskCovering.N13.Lower.Metric.Physical
meta import DiskCovering.N13.Lower.Metric.Exclusion
meta import DiskCovering.N13.Lower.Orbits.Flags
meta import DiskCovering.Exact.Certificate.IndexedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N13.Lower.Orbits.B9.Block000
meta import DiskCovering.N13.Lower.Orbits.B9.Block000
public import DiskCovering.N13.Lower.Orbits.B9.Block001
meta import DiskCovering.N13.Lower.Orbits.B9.Block001
public import DiskCovering.N13.Lower.Orbits.B9.Block002
meta import DiskCovering.N13.Lower.Orbits.B9.Block002
public import DiskCovering.N13.Lower.Orbits.B9.Block003
meta import DiskCovering.N13.Lower.Orbits.B9.Block003
public import DiskCovering.N13.Lower.Orbits.B9.Block004
meta import DiskCovering.N13.Lower.Orbits.B9.Block004
public import DiskCovering.N13.Lower.Orbits.B9.Block005
meta import DiskCovering.N13.Lower.Orbits.B9.Block005
public import DiskCovering.N13.Lower.Orbits.B9.Block006
meta import DiskCovering.N13.Lower.Orbits.B9.Block006
public import DiskCovering.N13.Lower.Orbits.B9.Block007
meta import DiskCovering.N13.Lower.Orbits.B9.Block007
public import DiskCovering.N13.Lower.Orbits.B9.Block008
meta import DiskCovering.N13.Lower.Orbits.B9.Block008
public import DiskCovering.N13.Lower.Orbits.B9.Block009
meta import DiskCovering.N13.Lower.Orbits.B9.Block009
public import DiskCovering.N13.Lower.Orbits.B9.Block010
meta import DiskCovering.N13.Lower.Orbits.B9.Block010
public import DiskCovering.N13.Lower.Orbits.B9.Block011
meta import DiskCovering.N13.Lower.Orbits.B9.Block011
public import DiskCovering.N13.Lower.Orbits.B9.Block012
meta import DiskCovering.N13.Lower.Orbits.B9.Block012
public import DiskCovering.N13.Lower.Orbits.B9.Block013
meta import DiskCovering.N13.Lower.Orbits.B9.Block013
public import DiskCovering.N13.Lower.Orbits.B9.Block014
meta import DiskCovering.N13.Lower.Orbits.B9.Block014
public import DiskCovering.N13.Lower.Orbits.B9.Block015
meta import DiskCovering.N13.Lower.Orbits.B9.Block015
public import DiskCovering.N13.Lower.Orbits.B9.Block016
meta import DiskCovering.N13.Lower.Orbits.B9.Block016
public import DiskCovering.N13.Lower.Orbits.B9.Block017
meta import DiskCovering.N13.Lower.Orbits.B9.Block017
public import DiskCovering.N13.Lower.Orbits.B9.Block018
meta import DiskCovering.N13.Lower.Orbits.B9.Block018
public import DiskCovering.N13.Lower.Orbits.B9.Block019
meta import DiskCovering.N13.Lower.Orbits.B9.Block019
public import DiskCovering.N13.Lower.Orbits.B9.Block020
meta import DiskCovering.N13.Lower.Orbits.B9.Block020
public import DiskCovering.N13.Lower.Orbits.B9.Block021
meta import DiskCovering.N13.Lower.Orbits.B9.Block021
meta import DiskCovering.N13.Lower.Metric.Partition
meta import DiskCovering.N13.Lower.Metric.Catalog
meta import DiskCovering.N13.Lower.Metric.Payload
meta import DiskCovering.N13.Lower.Metric.Checker
meta import DiskCovering.N13.Lower.Orbits.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Metric.B9

set_option maxRecDepth 4096

theorem physical0 : checkPhysicalRows 9 Orbit.B9.Block000.rows = true := by
  native_decide

theorem accepted0 : partitionCheck 9 Orbit.B9.Block000.rows = true := by
  native_decide

theorem physical1 : checkPhysicalRows 9 Orbit.B9.Block001.rows = true := by
  native_decide

theorem accepted1 : partitionCheck 9 Orbit.B9.Block001.rows = true := by
  native_decide

theorem physical2 : checkPhysicalRows 9 Orbit.B9.Block002.rows = true := by
  native_decide

theorem accepted2 : partitionCheck 9 Orbit.B9.Block002.rows = true := by
  native_decide

theorem physical3 : checkPhysicalRows 9 Orbit.B9.Block003.rows = true := by
  native_decide

theorem accepted3 : partitionCheck 9 Orbit.B9.Block003.rows = true := by
  native_decide

theorem physical4 : checkPhysicalRows 9 Orbit.B9.Block004.rows = true := by
  native_decide

theorem accepted4 : partitionCheck 9 Orbit.B9.Block004.rows = true := by
  native_decide

theorem physical5 : checkPhysicalRows 9 Orbit.B9.Block005.rows = true := by
  native_decide

theorem accepted5 : partitionCheck 9 Orbit.B9.Block005.rows = true := by
  native_decide

theorem physical6 : checkPhysicalRows 9 Orbit.B9.Block006.rows = true := by
  native_decide

theorem accepted6 : partitionCheck 9 Orbit.B9.Block006.rows = true := by
  native_decide

theorem physical7 : checkPhysicalRows 9 Orbit.B9.Block007.rows = true := by
  native_decide

theorem accepted7 : partitionCheck 9 Orbit.B9.Block007.rows = true := by
  native_decide

theorem physical8 : checkPhysicalRows 9 Orbit.B9.Block008.rows = true := by
  native_decide

theorem accepted8 : partitionCheck 9 Orbit.B9.Block008.rows = true := by
  native_decide

theorem physical9 : checkPhysicalRows 9 Orbit.B9.Block009.rows = true := by
  native_decide

theorem accepted9 : partitionCheck 9 Orbit.B9.Block009.rows = true := by
  native_decide

theorem physical10 : checkPhysicalRows 9 Orbit.B9.Block010.rows = true := by
  native_decide

theorem accepted10 : partitionCheck 9 Orbit.B9.Block010.rows = true := by
  native_decide

theorem physical11 : checkPhysicalRows 9 Orbit.B9.Block011.rows = true := by
  native_decide

theorem accepted11 : partitionCheck 9 Orbit.B9.Block011.rows = true := by
  native_decide

theorem physical12 : checkPhysicalRows 9 Orbit.B9.Block012.rows = true := by
  native_decide

theorem accepted12 : partitionCheck 9 Orbit.B9.Block012.rows = true := by
  native_decide

theorem physical13 : checkPhysicalRows 9 Orbit.B9.Block013.rows = true := by
  native_decide

theorem accepted13 : partitionCheck 9 Orbit.B9.Block013.rows = true := by
  native_decide

theorem physical14 : checkPhysicalRows 9 Orbit.B9.Block014.rows = true := by
  native_decide

theorem accepted14 : partitionCheck 9 Orbit.B9.Block014.rows = true := by
  native_decide

theorem physical15 : checkPhysicalRows 9 Orbit.B9.Block015.rows = true := by
  native_decide

theorem accepted15 : partitionCheck 9 Orbit.B9.Block015.rows = true := by
  native_decide

theorem physical16 : checkPhysicalRows 9 Orbit.B9.Block016.rows = true := by
  native_decide

theorem accepted16 : partitionCheck 9 Orbit.B9.Block016.rows = true := by
  native_decide

theorem physical17 : checkPhysicalRows 9 Orbit.B9.Block017.rows = true := by
  native_decide

theorem accepted17 : partitionCheck 9 Orbit.B9.Block017.rows = true := by
  native_decide

theorem physical18 : checkPhysicalRows 9 Orbit.B9.Block018.rows = true := by
  native_decide

theorem accepted18 : partitionCheck 9 Orbit.B9.Block018.rows = true := by
  native_decide

theorem physical19 : checkPhysicalRows 9 Orbit.B9.Block019.rows = true := by
  native_decide

theorem accepted19 : partitionCheck 9 Orbit.B9.Block019.rows = true := by
  native_decide

theorem physical20 : checkPhysicalRows 9 Orbit.B9.Block020.rows = true := by
  native_decide

theorem accepted20 : partitionCheck 9 Orbit.B9.Block020.rows = true := by
  native_decide

theorem physical21 : checkPhysicalRows 9 Orbit.B9.Block021.rows = true := by
  native_decide

theorem accepted21 : partitionCheck 9 Orbit.B9.Block021.rows = true := by
  native_decide

end DiskCovering.N13.Metric.B9
