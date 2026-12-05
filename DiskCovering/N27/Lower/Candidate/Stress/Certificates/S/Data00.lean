module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y0 : Fin 16 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, (-152552162618341874177506506133 / 50000000000000000000000000000), 0, 0, 0, 0, 0, 0, 0]

def b0 : Fin 16 → Interval.Bounds := ![sb117, sb180, sb181, sb117, sb117, sb117, sb182, sb181, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
