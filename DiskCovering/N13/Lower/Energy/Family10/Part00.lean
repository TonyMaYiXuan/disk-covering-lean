module

public import DiskCovering.N13.Lower.Energy.Partition
public import DiskCovering.N13.Lower.Energy.Physical
public import DiskCovering.N13.Lower.Combinatorics.B10.Block000
public import DiskCovering.N13.Lower.Combinatorics.B10.Block001
public import DiskCovering.N13.Lower.Combinatorics.B10.Block002
public import DiskCovering.N13.Lower.Combinatorics.B10.Block003
public import DiskCovering.N13.Lower.Combinatorics.B10.Block004
public import DiskCovering.N13.Lower.Combinatorics.B10.Block005
meta import DiskCovering.N13.Lower.Energy.Physical
meta import DiskCovering.N13.Lower.Energy.Exclusion
meta import DiskCovering.N13.Lower.Combinatorics.Flags
meta import DiskCovering.Exact.Certificate.IndexedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block000
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block001
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block002
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block003
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block004
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block005
meta import DiskCovering.N13.Lower.Energy.Partition
meta import DiskCovering.N13.Lower.Energy.Catalog
meta import DiskCovering.N13.Lower.Energy.Payload
meta import DiskCovering.N13.Lower.Energy.Checker
meta import DiskCovering.N13.Lower.Combinatorics.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Family10.Metric.B10
open DiskCovering.N13.Lower.Energy.Metric (checkPhysicalRows partitionCheck)

set_option maxRecDepth 4096

theorem physical0 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block000.rows = true := by
  native_decide

theorem accepted0 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block000.rows = true := by
  native_decide

theorem physical1 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block001.rows = true := by
  native_decide

theorem accepted1 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block001.rows = true := by
  native_decide

theorem physical2 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block002.rows = true := by
  native_decide

theorem accepted2 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block002.rows = true := by
  native_decide

theorem physical3 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block003.rows = true := by
  native_decide

theorem accepted3 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block003.rows = true := by
  native_decide

theorem physical4 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block004.rows = true := by
  native_decide

theorem accepted4 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block004.rows = true := by
  native_decide

theorem physical5 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block005.rows = true := by
  native_decide

theorem accepted5 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block005.rows = true := by
  native_decide

end DiskCovering.N13.Lower.Energy.Family10.Metric.B10
