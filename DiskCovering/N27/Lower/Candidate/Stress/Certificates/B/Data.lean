module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.DataPart
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

def y : Matrix (Fin 19) (Fin 19) ℚ := (Matrix.vecCons (y0) (Matrix.vecCons (y1) (Matrix.vecCons (y2) (Matrix.vecCons (y3) (Matrix.vecCons (y4) (Matrix.vecCons (y5) (Matrix.vecCons (y6) (Matrix.vecCons (y7) (Matrix.vecCons (y8) (Matrix.vecCons (y9) (Matrix.vecCons (y10) (Matrix.vecCons (y11) (Matrix.vecCons (y12) (Matrix.vecCons (y13) (Matrix.vecCons (y14) (Matrix.vecCons (y15) (Matrix.vecCons (y16) (Matrix.vecCons (y17) (Matrix.vecCons (y18) Matrix.vecEmpty)))))))))))))))))))

def boxes : Matrix (Fin 19) (Fin 19) Exact.Interval.Bounds := (Matrix.vecCons (b0) (Matrix.vecCons (b1) (Matrix.vecCons (b2) (Matrix.vecCons (b3) (Matrix.vecCons (b4) (Matrix.vecCons (b5) (Matrix.vecCons (b6) (Matrix.vecCons (b7) (Matrix.vecCons (b8) (Matrix.vecCons (b9) (Matrix.vecCons (b10) (Matrix.vecCons (b11) (Matrix.vecCons (b12) (Matrix.vecCons (b13) (Matrix.vecCons (b14) (Matrix.vecCons (b15) (Matrix.vecCons (b16) (Matrix.vecCons (b17) (Matrix.vecCons (b18) Matrix.vecEmpty)))))))))))))))))))

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
