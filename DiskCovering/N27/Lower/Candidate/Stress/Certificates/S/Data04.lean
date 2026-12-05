module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y4 : Fin 16 → ℚ := ![0, 0, 0, 0, 0, 0, (707585412141445744581805469007 / 100000000000000000000000000000), (16365993435668717467139954254337 / 1000000000000000000000000000000), 0, 0, 0, 0, 0, 0, 0, 0]

def b4 : Fin 16 → Interval.Bounds := ![sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb222, sb117, sb117, sb117, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
