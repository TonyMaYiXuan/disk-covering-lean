module

public import DiskCovering.N13.Lower.Energy.Partition
public import DiskCovering.N13.Lower.Energy.Physical
public import DiskCovering.N13.Lower.Combinatorics.B9.Block016
public import DiskCovering.N13.Lower.Combinatorics.B9.Block017
public import DiskCovering.N13.Lower.Combinatorics.B9.Block018
public import DiskCovering.N13.Lower.Combinatorics.B9.Block019
public import DiskCovering.N13.Lower.Combinatorics.B9.Block020
public import DiskCovering.N13.Lower.Combinatorics.B9.Block021
meta import DiskCovering.N13.Lower.Energy.Physical
meta import DiskCovering.N13.Lower.Energy.Exclusion
meta import DiskCovering.N13.Lower.Combinatorics.Flags
meta import DiskCovering.Exact.Certificate.IndexedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block016
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block017
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block018
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block019
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block020
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block021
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

namespace DiskCovering.N13.Lower.Energy.Family9.Metric.B9
open DiskCovering.N13.Lower.Energy.Metric (checkPhysicalRows partitionCheck)

set_option maxRecDepth 4096

theorem physical16 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block016.rows = true := by
  native_decide

theorem accepted16 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block016.rows = true := by
  native_decide

theorem physical17 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block017.rows = true := by
  native_decide

theorem accepted17 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block017.rows = true := by
  native_decide

theorem physical18 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block018.rows = true := by
  native_decide

theorem accepted18 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block018.rows = true := by
  native_decide

theorem physical19 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block019.rows = true := by
  native_decide

theorem accepted19 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block019.rows = true := by
  native_decide

theorem physical20 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block020.rows = true := by
  native_decide

theorem accepted20 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block020.rows = true := by
  native_decide

theorem physical21 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block021.rows = true := by
  native_decide

theorem accepted21 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block021.rows = true := by
  native_decide

end DiskCovering.N13.Lower.Energy.Family9.Metric.B9
