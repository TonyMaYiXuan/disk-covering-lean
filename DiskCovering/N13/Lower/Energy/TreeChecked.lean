module

public import DiskCovering.N13.Lower.Energy.TreeGeometry
meta import DiskCovering.N13.Lower.Energy.TreeGeometry
meta import DiskCovering.N13.Lower.Energy.Physical
meta import DiskCovering.N13.Lower.Energy.Partition
meta import DiskCovering.N13.Lower.Residual.Forest.Domain
meta import DiskCovering.N13.Lower.Residual.Forest.Checker
meta import DiskCovering.N13.Lower.Residual.Forest.TreeData
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

theorem forest_geometry_checked : treeGeometryCheck = true := by native_decide

end DiskCovering.N13.Lower.Energy.Metric
