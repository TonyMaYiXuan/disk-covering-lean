module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y13 : Fin 16 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, (915293668276478656504651443231 / 1000000000000000000000000000000), (-102937153944506570897390891781 / 62500000000000000000000000000), (161774907463974687498666137859 / 1000000000000000000000000000000), 0, 0, 0, 0, 0]

def b13 : Fin 16 → Interval.Bounds := ![sb165, sb117, sb117, sb117, sb192, sb117, sb162, sb164, sb193, sb117, sb117, sb117, sb117, sb117, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
