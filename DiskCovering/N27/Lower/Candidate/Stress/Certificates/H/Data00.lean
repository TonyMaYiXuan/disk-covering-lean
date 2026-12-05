module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

def y0 : Fin 5 → ℚ := ![(2566035420758508401757673229973 / 1000000000000000000000000000000), 0, 0, 0, (2282396897037432129031625224491 / 1000000000000000000000000000000)]

def b0 : Fin 5 → Interval.Bounds := ![sb156, sb117, sb117, sb117, sb20]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
