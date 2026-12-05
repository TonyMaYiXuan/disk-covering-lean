module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.MatrixResidual
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block010
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

def y6 : Fin 16 → ℚ := ![0, (-3945641601319845528861539266581 / 1000000000000000000000000000000), 0, 0, (-3397328010081686560917861705849 / 1000000000000000000000000000000), (-1083209607519970059748374577219 / 500000000000000000000000000000), 0, 0, (-152552162618341874177506506133 / 50000000000000000000000000000), 0, 0, 0, (-125092949918461093628876724831 / 50000000000000000000000000000), (-454807222719651340387809884211 / 1000000000000000000000000000000), 0, 0]

def b6 : Fin 16 → Interval.Bounds := ![sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb117, sb231, sb117, sb117, sb117, sb117]

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
