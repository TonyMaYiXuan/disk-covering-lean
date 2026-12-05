module

public import DiskCovering.N13.Lower.Metric.Routes
meta import DiskCovering.N13.Lower.Metric.Routes
meta import DiskCovering.N13.Lower.Metric.Assignment
meta import DiskCovering.N13.Lower.Metric.CandidateTransport
meta import DiskCovering.N13.Lower.Metric.Partition
meta import DiskCovering.N13.Lower.Orbits.Catalog
meta import DiskCovering.N13.Lower.Orbits.Checker
meta import DiskCovering.N13.Lower.Forest.Domain
meta import DiskCovering.N13.Lower.Forest.TreeData
meta import DiskCovering.N13.Lower.Forest.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N13.Lower.Orbits.B9.Block000
meta import DiskCovering.N13.Lower.Orbits.B9.Block001
meta import DiskCovering.N13.Lower.Orbits.B9.Block002
meta import DiskCovering.N13.Lower.Orbits.B9.Block003
meta import DiskCovering.N13.Lower.Orbits.B9.Block004
meta import DiskCovering.N13.Lower.Orbits.B9.Block005
meta import DiskCovering.N13.Lower.Orbits.B9.Block006
meta import DiskCovering.N13.Lower.Orbits.B9.Block007
meta import DiskCovering.N13.Lower.Orbits.B9.Block008
meta import DiskCovering.N13.Lower.Orbits.B9.Block009
meta import DiskCovering.N13.Lower.Orbits.B9.Block010
meta import DiskCovering.N13.Lower.Orbits.B9.Block011
meta import DiskCovering.N13.Lower.Orbits.B9.Block012
meta import DiskCovering.N13.Lower.Orbits.B9.Block013
meta import DiskCovering.N13.Lower.Orbits.B9.Block014
meta import DiskCovering.N13.Lower.Orbits.B9.Block015
meta import DiskCovering.N13.Lower.Orbits.B9.Block016
meta import DiskCovering.N13.Lower.Orbits.B9.Block017
meta import DiskCovering.N13.Lower.Orbits.B9.Block018
meta import DiskCovering.N13.Lower.Orbits.B9.Block019
meta import DiskCovering.N13.Lower.Orbits.B9.Block020
meta import DiskCovering.N13.Lower.Orbits.B9.Block021
meta import DiskCovering.N13.Lower.Orbits.B10.Block000
meta import DiskCovering.N13.Lower.Orbits.B10.Block001
meta import DiskCovering.N13.Lower.Orbits.B10.Block002
meta import DiskCovering.N13.Lower.Orbits.B10.Block003
meta import DiskCovering.N13.Lower.Orbits.B10.Block004
meta import DiskCovering.N13.Lower.Orbits.B10.Block005
meta import DiskCovering.N13.Lower.Orbits.B10.Block006
meta import DiskCovering.N13.Lower.Orbits.B10.Block007
meta import DiskCovering.N13.Lower.Orbits.B10.Block008
meta import DiskCovering.N13.Lower.Orbits.B10.Block009
meta import DiskCovering.N13.Lower.Orbits.B10.Block010
meta import DiskCovering.N13.Lower.Orbits.B11.Block000
meta import DiskCovering.N13.Lower.Orbits.B11.Block001
meta import DiskCovering.N13.Lower.Orbits.B11.Block002
meta import DiskCovering.N13.Lower.Orbits.B11.Block003
meta import DiskCovering.N13.Lower.Orbits.B11.Block004
meta import DiskCovering.N13.Lower.Orbits.B12.Block000
meta import DiskCovering.N13.Lower.Orbits.B12.Block001

@[expose] public section

namespace DiskCovering.N13.Metric

set_option maxRecDepth 100000 in
theorem assignment_checked : checkAssignment = true := by native_decide

set_option maxRecDepth 100000 in
theorem routes_checked : checkRoutes = true := by native_decide

end DiskCovering.N13.Metric
