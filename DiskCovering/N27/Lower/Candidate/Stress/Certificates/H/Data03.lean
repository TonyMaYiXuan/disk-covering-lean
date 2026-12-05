module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

def y3 : Fin 5 → ℚ := ![0, 0, 0, (-841836941798883639984741574877 / 40000000000000000000000000000), (-2138986483008215132467056598439 / 250000000000000000000000000000)]

def b3 : Fin 5 → Interval.Bounds := ![sb117, sb117, sb117, sb125, sb49]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
