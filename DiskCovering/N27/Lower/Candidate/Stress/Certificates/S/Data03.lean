module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y3 : Fin 16 → ℚ := ![0, 0, (-1083209607519970059748374577219 / 500000000000000000000000000000), (-501078767932014540829651788221 / 100000000000000000000000000000), 0, 0, (2924247697410414057118864153081 / 125000000000000000000000000000), (54108767986326297809716380645221 / 1000000000000000000000000000000), 0, 0, 0, 0, 0, 0, 0, 0]

def b3 : Fin 16 → Interval.Bounds := ![sb117, sb117, sb117, sb117, sb213, sb117, sb117, sb117, sb117, sb216, sb117, sb117, sb117, sb117, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
