module

public import DiskCovering.N13.Lower.Metric.Partition
public import DiskCovering.N13.Lower.Metric.Physical
meta import DiskCovering.N13.Lower.Metric.Physical
meta import DiskCovering.N13.Lower.Metric.Exclusion
meta import DiskCovering.N13.Lower.Orbits.Flags
meta import DiskCovering.Exact.Certificate.IndexedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N13.Lower.Orbits.B10.Block000
meta import DiskCovering.N13.Lower.Orbits.B10.Block000
public import DiskCovering.N13.Lower.Orbits.B10.Block001
meta import DiskCovering.N13.Lower.Orbits.B10.Block001
public import DiskCovering.N13.Lower.Orbits.B10.Block002
meta import DiskCovering.N13.Lower.Orbits.B10.Block002
public import DiskCovering.N13.Lower.Orbits.B10.Block003
meta import DiskCovering.N13.Lower.Orbits.B10.Block003
public import DiskCovering.N13.Lower.Orbits.B10.Block004
meta import DiskCovering.N13.Lower.Orbits.B10.Block004
public import DiskCovering.N13.Lower.Orbits.B10.Block005
meta import DiskCovering.N13.Lower.Orbits.B10.Block005
public import DiskCovering.N13.Lower.Orbits.B10.Block006
meta import DiskCovering.N13.Lower.Orbits.B10.Block006
public import DiskCovering.N13.Lower.Orbits.B10.Block007
meta import DiskCovering.N13.Lower.Orbits.B10.Block007
public import DiskCovering.N13.Lower.Orbits.B10.Block008
meta import DiskCovering.N13.Lower.Orbits.B10.Block008
public import DiskCovering.N13.Lower.Orbits.B10.Block009
meta import DiskCovering.N13.Lower.Orbits.B10.Block009
public import DiskCovering.N13.Lower.Orbits.B10.Block010
meta import DiskCovering.N13.Lower.Orbits.B10.Block010
meta import DiskCovering.N13.Lower.Metric.Partition
meta import DiskCovering.N13.Lower.Metric.Catalog
meta import DiskCovering.N13.Lower.Metric.Payload
meta import DiskCovering.N13.Lower.Metric.Checker
meta import DiskCovering.N13.Lower.Orbits.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Metric.B10

set_option maxRecDepth 4096

theorem physical0 : checkPhysicalRows 10 Orbit.B10.Block000.rows = true := by
  native_decide

theorem accepted0 : partitionCheck 10 Orbit.B10.Block000.rows = true := by
  native_decide

theorem physical1 : checkPhysicalRows 10 Orbit.B10.Block001.rows = true := by
  native_decide

theorem accepted1 : partitionCheck 10 Orbit.B10.Block001.rows = true := by
  native_decide

theorem physical2 : checkPhysicalRows 10 Orbit.B10.Block002.rows = true := by
  native_decide

theorem accepted2 : partitionCheck 10 Orbit.B10.Block002.rows = true := by
  native_decide

theorem physical3 : checkPhysicalRows 10 Orbit.B10.Block003.rows = true := by
  native_decide

theorem accepted3 : partitionCheck 10 Orbit.B10.Block003.rows = true := by
  native_decide

theorem physical4 : checkPhysicalRows 10 Orbit.B10.Block004.rows = true := by
  native_decide

theorem accepted4 : partitionCheck 10 Orbit.B10.Block004.rows = true := by
  native_decide

theorem physical5 : checkPhysicalRows 10 Orbit.B10.Block005.rows = true := by
  native_decide

theorem accepted5 : partitionCheck 10 Orbit.B10.Block005.rows = true := by
  native_decide

theorem physical6 : checkPhysicalRows 10 Orbit.B10.Block006.rows = true := by
  native_decide

theorem accepted6 : partitionCheck 10 Orbit.B10.Block006.rows = true := by
  native_decide

theorem physical7 : checkPhysicalRows 10 Orbit.B10.Block007.rows = true := by
  native_decide

theorem accepted7 : partitionCheck 10 Orbit.B10.Block007.rows = true := by
  native_decide

theorem physical8 : checkPhysicalRows 10 Orbit.B10.Block008.rows = true := by
  native_decide

theorem accepted8 : partitionCheck 10 Orbit.B10.Block008.rows = true := by
  native_decide

theorem physical9 : checkPhysicalRows 10 Orbit.B10.Block009.rows = true := by
  native_decide

theorem accepted9 : partitionCheck 10 Orbit.B10.Block009.rows = true := by
  native_decide

theorem physical10 : checkPhysicalRows 10 Orbit.B10.Block010.rows = true := by
  native_decide

theorem accepted10 : partitionCheck 10 Orbit.B10.Block010.rows = true := by
  native_decide

end DiskCovering.N13.Metric.B10
