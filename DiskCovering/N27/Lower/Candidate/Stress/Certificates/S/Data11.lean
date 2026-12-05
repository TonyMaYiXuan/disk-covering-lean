module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block011
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y11 : Fin 16 → ℚ := ![0, 0, 0, 0, 0, 0, (1083209607519970059748374577219 / 500000000000000000000000000000), 0, 0, 0, 0, 0, 0, 0, 0, 0]

def b11 : Fin 16 → Interval.Bounds := ![sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb266, sb267]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
