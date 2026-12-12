module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.DataPart
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

def y : Matrix (Fin 5) (Fin 5) ℚ := ![y0, y1, y2, y3, y4]

def boxes : Matrix (Fin 5) (Fin 5) Exact.Interval.Bounds := ![b0, b1, b2, b3, b4]

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
