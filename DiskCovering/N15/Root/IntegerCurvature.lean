module

public import DiskCovering.N15.Root.CertificateCore

@[expose] public section

/-! The integer coefficient mass used in the contraction certificate. -/
namespace DiskCovering.N15.Root

def Quadratic.curvatureNumerator (p : Quadratic) : ℤ :=
  2 * (p.quadratic.map fun t => |t.1|).sum

theorem Quadratic.curvature_eq_numerator (p : Quadratic) :
    p.curvature = (p.curvatureNumerator : ℚ) := by
  simp [Quadratic.curvature, Quadratic.curvatureNumerator, Function.comp_def, Int.cast_abs]

end DiskCovering.N15.Root
