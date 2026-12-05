module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data04
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data05
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data06
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data07
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data08
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data09
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data10
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data11
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data12
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data13
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data14
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data15
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y : Matrix (Fin 16) (Fin 16) ℚ := ![y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15]

def boxes : Matrix (Fin 16) (Fin 16) Interval.Bounds := ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
