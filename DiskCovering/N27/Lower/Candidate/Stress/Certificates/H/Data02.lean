module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block006
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

def y2 : Fin 5 → ℚ := ![0, 0, (5094218828580916868344910559673 / 1000000000000000000000000000000), 0, (491629892783036897145628630311 / 200000000000000000000000000000)]

def b2 : Fin 5 → Interval.Bounds := ![sb117, sb117, sb155, sb117, sb58]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
