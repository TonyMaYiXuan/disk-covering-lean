module

public import DiskCovering.N13.Lower.Energy.Partition
public import DiskCovering.N13.Lower.Energy.Physical
public import DiskCovering.N13.Lower.Combinatorics.B9.Block011
public import DiskCovering.N13.Lower.Combinatorics.B9.Block012
public import DiskCovering.N13.Lower.Combinatorics.B9.Block013
public import DiskCovering.N13.Lower.Combinatorics.B9.Block014
public import DiskCovering.N13.Lower.Combinatorics.B9.Block015
meta import DiskCovering.N13.Lower.Energy.Physical
meta import DiskCovering.N13.Lower.Energy.Exclusion
meta import DiskCovering.N13.Lower.Combinatorics.Flags
meta import DiskCovering.Exact.Certificate.IndexedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block011
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block012
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block013
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block014
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block015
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

theorem physical11 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block011.rows = true := by
  native_decide

theorem accepted11 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block011.rows = true := by
  native_decide

theorem physical12 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block012.rows = true := by
  native_decide

theorem accepted12 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block012.rows = true := by
  native_decide

theorem physical13 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block013.rows = true := by
  native_decide

theorem accepted13 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block013.rows = true := by
  native_decide

theorem physical14 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block014.rows = true := by
  native_decide

theorem accepted14 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block014.rows = true := by
  native_decide

theorem physical15 : checkPhysicalRows 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block015.rows = true := by
  native_decide

theorem accepted15 : partitionCheck 9 DiskCovering.N13.Lower.Combinatorics.B9.Orbit.Block015.rows = true := by
  native_decide

end DiskCovering.N13.Lower.Energy.Family9.Metric.B9
