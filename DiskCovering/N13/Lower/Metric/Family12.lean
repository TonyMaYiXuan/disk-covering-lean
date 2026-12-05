module

public import DiskCovering.N13.Lower.Metric.Partition
public import DiskCovering.N13.Lower.Metric.Physical
meta import DiskCovering.N13.Lower.Metric.Physical
meta import DiskCovering.N13.Lower.Metric.Exclusion
meta import DiskCovering.N13.Lower.Orbits.Flags
meta import DiskCovering.Exact.Certificate.IndexedBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N13.Lower.Orbits.B12.Block000
meta import DiskCovering.N13.Lower.Orbits.B12.Block000
public import DiskCovering.N13.Lower.Orbits.B12.Block001
meta import DiskCovering.N13.Lower.Orbits.B12.Block001
meta import DiskCovering.N13.Lower.Metric.Partition
meta import DiskCovering.N13.Lower.Metric.Catalog
meta import DiskCovering.N13.Lower.Metric.Payload
meta import DiskCovering.N13.Lower.Metric.Checker
meta import DiskCovering.N13.Lower.Orbits.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Metric.B12

set_option maxRecDepth 4096

theorem physical0 : checkPhysicalRows 12 Orbit.B12.Block000.rows = true := by
  native_decide

theorem accepted0 : partitionCheck 12 Orbit.B12.Block000.rows = true := by
  native_decide

theorem physical1 : checkPhysicalRows 12 Orbit.B12.Block001.rows = true := by
  native_decide

theorem accepted1 : partitionCheck 12 Orbit.B12.Block001.rows = true := by
  native_decide

end DiskCovering.N13.Metric.B12
