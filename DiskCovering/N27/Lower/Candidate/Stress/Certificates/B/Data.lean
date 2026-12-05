module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data04
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data05
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data06
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data07
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data08
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data09
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data10
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data11
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data12
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data13
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data14
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data15
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data16
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data17
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data18
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

def y : Matrix (Fin 19) (Fin 19) ℚ := ![y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18]

def boxes : Matrix (Fin 19) (Fin 19) Interval.Bounds := ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
