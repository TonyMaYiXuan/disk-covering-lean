module

public import DiskCovering.N13.Lower.Metric.TreeGeometry
meta import DiskCovering.N13.Lower.Metric.TreeGeometry
meta import DiskCovering.N13.Lower.Metric.Physical
meta import DiskCovering.N13.Lower.Metric.Partition
meta import DiskCovering.N13.Lower.Forest.Domain
meta import DiskCovering.N13.Lower.Forest.Checker
meta import DiskCovering.N13.Lower.Forest.TreeData
meta import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N13.Metric

theorem forest_geometry_checked : treeGeometryCheck = true := by native_decide

end DiskCovering.N13.Metric
