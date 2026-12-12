module

public import DiskCovering.N13.Lower.Energy.Routes
meta import DiskCovering.N13.Lower.Energy.Routes
meta import DiskCovering.N13.Lower.Energy.Assignment
meta import DiskCovering.N13.Lower.Energy.CandidateTransport
meta import DiskCovering.N13.Lower.Energy.Partition
meta import DiskCovering.N13.Lower.Combinatorics.Catalog
meta import DiskCovering.N13.Lower.Combinatorics.Checker
meta import DiskCovering.N13.Lower.Residual.Forest.Domain
meta import DiskCovering.N13.Lower.Residual.Forest.TreeData
meta import DiskCovering.N13.Lower.Residual.Forest.Checker
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block000
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block001
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block002
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block003
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block004
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block005
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block006
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block007
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block008
meta import DiskCovering.N13.Lower.Combinatorics.B9.Block009
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block000
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block001
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block002
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block003
meta import DiskCovering.N13.Lower.Combinatorics.B10.Block004
meta import DiskCovering.N13.Lower.Combinatorics.B11.Block000
meta import DiskCovering.N13.Lower.Combinatorics.B11.Block001
meta import DiskCovering.N13.Lower.Combinatorics.B12.Block000
meta import DiskCovering.N13.Lower.Combinatorics.B12.Block001

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

set_option maxRecDepth 100000 in
theorem assignment_checked : checkAssignment = true := by native_decide

set_option maxRecDepth 100000 in
theorem routes_checked : checkRoutes = true := by native_decide

end DiskCovering.N13.Lower.Energy.Metric
