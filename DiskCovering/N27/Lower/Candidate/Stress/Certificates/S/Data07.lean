module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block010
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y7 : Fin 16 → ℚ := ![0, 0, 0, 0, 0, 0, (707585412141445744581805469007 / 100000000000000000000000000000), (16365993435668717467139954254337 / 1000000000000000000000000000000), 0, 0, 0, 0, (687869379410098788109591972413 / 500000000000000000000000000000), (988703706688860049786784466451 / 500000000000000000000000000000), 0, 0]

def b7 : Fin 16 → Interval.Bounds := ![sb117, sb117, sb117, sb117, sb235, sb117, sb117, sb117, sb117, sb117, sb117, sb237, sb117, sb117, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
