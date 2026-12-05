module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block006
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

def y1 : Fin 5 → ℚ := ![(-1024372592155717960720846828247 / 125000000000000000000000000000), (-16389961474491487371533549251951 / 1000000000000000000000000000000), 0, 0, (12268503067045845624256566941349 / 500000000000000000000000000000)]

def b1 : Fin 5 → Interval.Bounds := ![sb151, sb146, sb117, sb117, sb30]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
