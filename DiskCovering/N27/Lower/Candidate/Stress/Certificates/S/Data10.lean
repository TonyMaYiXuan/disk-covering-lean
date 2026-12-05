module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block011
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y10 : Fin 16 → ℚ := ![0, 0, 0, 0, (3397328010081686560917861705849 / 1000000000000000000000000000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def b10 : Fin 16 → Interval.Bounds := ![sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb264, sb265, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
