module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y12 : Fin 16 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, (640463607108488998939318959957 / 1000000000000000000000000000000), (-288115184036719809437076147471 / 250000000000000000000000000000), (163115184036719809437076147471 / 250000000000000000000000000000), 0, 0, 0, 0, 0]

def b12 : Fin 16 → Interval.Bounds := ![sb185, sb117, sb117, sb117, sb176, sb117, sb173, sb174, sb187, sb117, sb117, sb117, sb117, sb117, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
