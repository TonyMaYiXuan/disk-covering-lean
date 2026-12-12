module

public import DiskCovering.N13.Lower.Energy.Partition
public import DiskCovering.N13.Lower.Energy.Physical
public import DiskCovering.N13.Lower.Combinatorics.B10.Block006
public import DiskCovering.N13.Lower.Combinatorics.B10.Block007
public import DiskCovering.N13.Lower.Combinatorics.B10.Block008
public import DiskCovering.N13.Lower.Combinatorics.B10.Block009
public import DiskCovering.N13.Lower.Combinatorics.B10.Block010
meta import DiskCovering.N13.Lower.Energy.Physical
meta import DiskCovering.N13.Lower.Energy.Exclusion
meta import DiskCovering.N13.Lower.Combinatorics.Flags
meta import DiskCovering.Exact.Certificate.IndexedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block006
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block007
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block008
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block009
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block010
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

theorem physical6 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block006.rows = true := by
  native_decide

theorem accepted6 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block006.rows = true := by
  native_decide

theorem physical7 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block007.rows = true := by
  native_decide

theorem accepted7 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block007.rows = true := by
  native_decide

theorem physical8 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block008.rows = true := by
  native_decide

theorem accepted8 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block008.rows = true := by
  native_decide

theorem physical9 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block009.rows = true := by
  native_decide

theorem accepted9 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block009.rows = true := by
  native_decide

theorem physical10 : checkPhysicalRows 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block010.rows = true := by
  native_decide

theorem accepted10 : partitionCheck 10 DiskCovering.N13.Lower.Combinatorics.B10.Orbit.Block010.rows = true := by
  native_decide

end DiskCovering.N13.Lower.Energy.Family10.Metric.B10
