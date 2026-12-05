module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

def y4 : Fin 5 → ℚ := ![0, 0, 0, 0, 1]

def b4 : Fin 5 → Interval.Bounds := ![sb117, sb117, sb117, sb117, sb10]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
