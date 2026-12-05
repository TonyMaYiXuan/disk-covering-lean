module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data04
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

def y : Matrix (Fin 5) (Fin 5) ℚ := ![y0, y1, y2, y3, y4]

def boxes : Matrix (Fin 5) (Fin 5) Interval.Bounds := ![b0, b1, b2, b3, b4]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
