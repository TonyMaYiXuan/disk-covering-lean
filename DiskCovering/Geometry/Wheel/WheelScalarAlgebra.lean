module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!

Exact scalar algebra for the corrected regular-wheel area argument.
`sectorSecondFormula` is explicitly a formula, not an assertion about `deriv`.
The calculus identity connecting that formula to F'' is supplied separately
in `DiskCovering.Geometry.Wheel.WheelAreaCalculus`.
No numerical test, opaque positivity oracle, or extra axiom is used here.

-/

namespace DiskCovering.Geometry.Wheel.WheelScalarAlgebra
noncomputable section

/-- Eliminate the cosine parameter from the derivative at the regular wheel.
This identity replaces the original paper's numerical derivative test. -/
theorem endpoint_derivative_identity {r C : ℝ}
    (hroot : r * (1 + 2 * C) = 1) :
    r ^ 2 * (3 * C ^ 2 - C - 1) = (r ^ 2 - 8 * r + 3) / 4 := by
  have hsquare := congrArg (fun x : ℝ => x ^ 2) hroot
  have hscaled := congrArg (fun x : ℝ => r * x) hroot
  nlinarith [hroot, hsquare, hscaled]

/-- Uniform rational radius window covering all three actual radii. -/
theorem endpoint_derivative_negative {r : ℝ}
    (hlo : (789 : ℝ) / 2000 ≤ r) (hhi : r ≤ 1 / 2) :
    (r ^ 2 - 8 * r + 3) / 4 < 0 := by
  have hleft : 0 ≤ r - (789 : ℝ) / 2000 := sub_nonneg.mpr hlo
  have hright : r + (789 : ℝ) / 2000 - 8 ≤ 0 := by linarith [hhi]
  have hproduct := mul_nonpos_of_nonneg_of_nonpos hleft hright
  nlinarith [hproduct]

theorem endpoint_cosine_derivative_negative {r C : ℝ}
    (hroot : r * (1 + 2 * C) = 1)
    (hlo : (789 : ℝ) / 2000 ≤ r) (hhi : r ≤ 1 / 2) :
    r ^ 2 * (3 * C ^ 2 - C - 1) < 0 := by
  rw [endpoint_derivative_identity hroot]
  exact endpoint_derivative_negative hlo hhi

/-- The exact numerator controlling the sign of the curved-sector F''.
Here s=sin(alpha/2), c=cos(alpha/2), q=sqrt(1-r^2*s^2). -/
def curvatureBracket (r s c q : ℝ) : ℝ :=
  2 * c * q ^ 3 - r * (2 * c ^ 2 - s ^ 2) +
    r ^ 3 * s ^ 2 * (c ^ 2 - s ^ 2)

/-- Positive factor decomposition; only the two defining identities are used. -/
theorem curvatureBracket_identity {r s c q : ℝ}
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hroot : q ^ 2 = 1 - r ^ 2 * s ^ 2) :
    curvatureBracket r s c q =
      2 * c * q ^ 2 * (q - r) +
        r * (1 - c) * ((1 - r ^ 2) * (1 + 3 * c) + 2 * r ^ 2 * c ^ 3) := by
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith [hcircle]
  calc
    curvatureBracket r s c q =
        2 * c * q ^ 2 * (q - r) +
          r * (2 * c * q ^ 2 - (2 * c ^ 2 - s ^ 2) +
            r ^ 2 * s ^ 2 * (c ^ 2 - s ^ 2)) := by
      unfold curvatureBracket
      ring
    _ = 2 * c * q ^ 2 * (q - r) +
        r * (1 - c) * ((1 - r ^ 2) * (1 + 3 * c) +
          2 * r ^ 2 * c ^ 3) := by
      rw [hroot, hs]
      ring

theorem curvatureBracket_nonneg {r s c q : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hqr : r ≤ q)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hroot : q ^ 2 = 1 - r ^ 2 * s ^ 2) :
    0 ≤ curvatureBracket r s c q := by
  rw [curvatureBracket_identity hcircle hroot]
  have hrr : 0 ≤ 1 - r ^ 2 := by nlinarith [hr0, hr1]
  have hc : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hq : 0 ≤ q - r := sub_nonneg.mpr hqr
  positivity

theorem curvatureBracket_pos {r s c q : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hqr : r ≤ q)
    (hcircle : c ^ 2 + s ^ 2 = 1)
    (hroot : q ^ 2 = 1 - r ^ 2 * s ^ 2) :
    0 < curvatureBracket r s c q := by
  rw [curvatureBracket_identity hcircle hroot]
  have hrr : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr1]
  have hc : 0 < 1 - c := sub_pos.mpr hc1
  have hq : 0 ≤ q - r := sub_nonneg.mpr hqr
  have hleft : 0 ≤ 2 * c * q ^ 2 * (q - r) := by positivity
  have hright :
      0 < r * (1 - c) * ((1 - r ^ 2) * (1 + 3 * c) + 2 * r ^ 2 * c ^ 3) := by
    positivity
  exact add_pos_of_nonneg_of_pos hleft hright

/-- The actual square root has the sign and comparison needed by the
factorization; it is not an arbitrary algebraic conjugate. -/
theorem actual_root_bounds {r s c : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    0 < Real.sqrt (1 - r ^ 2 * s ^ 2) ∧
      r ≤ Real.sqrt (1 - r ^ 2 * s ^ 2) ∧
      (Real.sqrt (1 - r ^ 2 * s ^ 2)) ^ 2 = 1 - r ^ 2 * s ^ 2 := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [hr0, hrhalf]
  have hmul := mul_le_mul_of_nonneg_left hs2 (sq_nonneg r)
  have hrad : 0 < 1 - r ^ 2 * s ^ 2 := by nlinarith [hmul, hr2]
  have hpos : 0 < Real.sqrt (1 - r ^ 2 * s ^ 2) := Real.sqrt_pos.2 hrad
  have hsqrt := Real.sq_sqrt hrad.le
  refine ⟨hpos, ?_, hsqrt⟩
  nlinarith [hsqrt, hmul, hr2]

/-- Formula for the second derivative of
F_r(alpha)=asin(r*sin(alpha/2))
-r*sin(alpha/2)*sqrt(1-r^2*sin(alpha/2)^2)+r^2*sin(alpha)/2.
The derivative identity itself is deliberately not assumed or asserted. -/
def sectorSecondFormula (r alpha : ℝ) : ℝ :=
  let s := Real.sin (alpha / 2)
  let c := Real.cos (alpha / 2)
  let q := Real.sqrt (1 - r ^ 2 * s ^ 2)
  (-(r ^ 2 * s * curvatureBracket r s c q)) / (2 * q ^ 3)

theorem sectorSecondFormula_nonpos {r alpha : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi) :
    sectorSecondFormula r alpha ≤ 0 := by
  let s := Real.sin (alpha / 2)
  let c := Real.cos (alpha / 2)
  let q := Real.sqrt (1 - r ^ 2 * s ^ 2)
  have hcircle : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hs0 : 0 ≤ s := by
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos])
  have hc0 : 0 ≤ c := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  have hc1 : c ≤ 1 := Real.cos_le_one _
  obtain ⟨hqpos, hqr, hq2⟩ := actual_root_bounds hr0 hrhalf hcircle
  have hB := curvatureBracket_nonneg hr0 (by linarith) hc0 hc1 hqr hcircle hq2
  change -(r ^ 2 * s * curvatureBracket r s c q) / (2 * q ^ 3) ≤ 0
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

end
end DiskCovering.Geometry.Wheel.WheelScalarAlgebra
