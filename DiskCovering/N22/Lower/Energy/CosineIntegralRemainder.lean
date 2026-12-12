module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
The complete-angle quadratic remainder used by the 22-disk energy gates.
The anchor need not belong to the smaller target box.  No local-Hessian
argument or finite angle sampling occurs in these statements.

Source proposal: not compiled in the authoring session.
-/

namespace DiskCovering.N22.Lower.Energy.CosineIntegralRemainder

open Set MeasureTheory

noncomputable section

def kernel (a x t : ℝ) : ℝ := (1 - t) * Real.cos (a + t * (x-a))

def coefficient (a x : ℝ) : ℝ := 2 * ∫ t in (0 : ℝ)..1, kernel a x t

private theorem kernel_continuous (a x : ℝ) : Continuous (kernel a x) := by
  unfold kernel
  fun_prop

private def primitive (a x t : ℝ) : ℝ :=
  (1-t) * Real.sin (a+t*(x-a)) * (x-a) - Real.cos (a+t*(x-a))

private theorem primitive_hasDeriv (a x t : ℝ) :
    HasDerivAt (primitive a x) (kernel a x t * (x-a)^2) t := by
  have ht : HasDerivAt (fun u : ℝ => a+u*(x-a)) (x-a) t := by
    convert (hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const (x-a)) using 1
    · rfl
    · ring
  have hs := (Real.hasDerivAt_sin (a+t*(x-a))).comp t ht
  have hc := (Real.hasDerivAt_cos (a+t*(x-a))).comp t ht
  have h₁ := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hd := ((h₁.mul hs).mul_const (x-a)).sub hc
  convert hd using 1
  · rfl
  · dsimp [kernel]
    ring

private theorem triangle_integral :
    (∫ t in (0 : ℝ)..1, (1-t)) = (1/2 : ℝ) := by
  change (∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t - id t) = 1/2
  rw [intervalIntegral.integral_sub (μ := volume)
    (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)]
  change (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - (∫ t in (0 : ℝ)..1, t) = 1/2
  rw [integral_id]
  norm_num

/-- The identity is valid even when `x = a`; it does not divide by the step. -/
theorem remainder_identity (a x : ℝ) :
    Real.cos a - Real.cos x - Real.sin a * (x-a) =
      coefficient a x / 2 * (x-a)^2 := by
  have hc : Continuous (fun t : ℝ => kernel a x t * (x-a)^2) :=
    (kernel_continuous a x).mul continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitive_hasDeriv a x t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at h
  simp only [primitive, sub_self, sub_zero, zero_mul, add_zero, one_mul] at h
  rw [show a + (x-a) = x by ring] at h
  unfold coefficient
  linarith

theorem coefficient_self (a : ℝ) : coefficient a a = Real.cos a := by
  unfold coefficient kernel
  simp only [sub_self, mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const, triangle_integral]
  ring

/-- The integral coefficient decreases with the endpoint on `[0, pi]`.
Both sides of the anchor are allowed. -/
theorem coefficient_antitone {a x y : ℝ}
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hypi : y ≤ Real.pi) :
    coefficient a y ≤ coefficient a x := by
  unfold coefficient
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((kernel_continuous a y).intervalIntegrable 0 1)
    ((kernel_continuous a x).intervalIntegrable 0 1)
  intro t ht
  have hleft : 0 ≤ a+t*(x-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) ha0, mul_nonneg ht.1 hx0]
  have hright : a+t*(y-a) ≤ Real.pi := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hapi),
      mul_nonneg ht.1 (sub_nonneg.mpr hypi)]
  have horder : a+t*(x-a) ≤ a+t*(y-a) := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hxy)]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hleft hright horder
  exact mul_le_mul_of_nonneg_left hcos (sub_nonneg.mpr ht.2)

theorem coefficient_ge_neg_one (a x : ℝ) : -1 ≤ coefficient a x := by
  have hc : Continuous (fun t : ℝ => -(1-t)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hc.intervalIntegrable 0 1)
    ((kernel_continuous a x).intervalIntegrable 0 1)
    (fun t ht => by
      have hm := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (a+t*(x-a)))
        (sub_nonneg.mpr ht.2)
      simpa [kernel] using hm)
  rw [intervalIntegral.integral_neg, triangle_integral] at h
  unfold coefficient
  linarith

/-- A cancellation-free enclosure of the integral remainder.  This is useful
when the reference and endpoint are very close, where subtracting rounded
cosines and dividing by the squared displacement loses precision. -/
theorem cos_upper_le_coefficient {a x upper : ℝ}
    (ha0 : 0 ≤ a) (hx0 : 0 ≤ x) (hau : a ≤ upper) (hxu : x ≤ upper)
    (hupi : upper ≤ Real.pi) : Real.cos upper ≤ coefficient a x := by
  have hc : Continuous (fun t : ℝ => (1-t)*Real.cos upper) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hc.intervalIntegrable 0 1) ((kernel_continuous a x).intervalIntegrable 0 1)
    (fun t ht => by
      have hv0 : 0 ≤ a+t*(x-a) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) ha0, mul_nonneg ht.1 hx0]
      have hvu : a+t*(x-a) ≤ upper := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hau),
          mul_nonneg ht.1 (sub_nonneg.mpr hxu)]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hv0 hupi hvu
      exact mul_le_mul_of_nonneg_left hcos (sub_nonneg.mpr ht.2))
  rw [intervalIntegral.integral_mul_const, triangle_integral] at h
  unfold coefficient
  linarith

/-- Full-domain lower bound; this is the universal `-1` fallback used for
angle intervals extending beyond a half turn. -/
theorem universal_lower (a x : ℝ) :
    1-Real.cos a + Real.sin a*(x-a) - (x-a)^2/2 ≤ 1-Real.cos x := by
  have hi := remainder_identity a x
  have hmul := mul_le_mul_of_nonneg_right (coefficient_ge_neg_one a x)
    (sq_nonneg (x-a))
  nlinarith

/-- Any certified lower endpoint for the integral coefficient at `upper`
works throughout `[0, upper]`, with no assumption `anchor ≤ x`. -/
theorem half_turn_lower {anchor upper x mu : ℝ}
    (ha0 : 0 ≤ anchor) (hapi : anchor ≤ Real.pi)
    (hx0 : 0 ≤ x) (hxu : x ≤ upper) (hupi : upper ≤ Real.pi)
    (hmu : mu ≤ coefficient anchor upper) :
    1-Real.cos anchor + Real.sin anchor*(x-anchor) +
      mu/2*(x-anchor)^2 ≤ 1-Real.cos x := by
  have hc := hmu.trans (coefficient_antitone ha0 hapi hx0 hxu hupi)
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (x-anchor))
  have hi := remainder_identity anchor x
  nlinarith

/-- A quotient at a distinct endpoint is exactly the integral coefficient.
This is the expression enclosed by the rational trigonometric checker. -/
theorem coefficient_eq_quotient {a x : ℝ} (hxa : x ≠ a) :
    coefficient a x =
      2*(Real.cos a-Real.cos x-Real.sin a*(x-a))/(x-a)^2 := by
  have hz : (x-a)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hxa)
  apply (eq_div_iff hz).2
  have hi := remainder_identity a x
  nlinarith

/-- Direct consumer form matching the finite all-angle gates. -/
theorem half_turn_lower_of_quotient {anchor upper x mu : ℝ}
    (ha0 : 0 ≤ anchor) (hapi : anchor ≤ Real.pi)
    (hx0 : 0 ≤ x) (hxu : x ≤ upper) (hupi : upper ≤ Real.pi)
    (hne : upper ≠ anchor)
    (hmu : mu ≤ 2*(Real.cos anchor-Real.cos upper-
      Real.sin anchor*(upper-anchor))/(upper-anchor)^2) :
    1-Real.cos anchor + Real.sin anchor*(x-anchor) +
      mu/2*(x-anchor)^2 ≤ 1-Real.cos x := by
  apply half_turn_lower ha0 hapi hx0 hxu hupi
  rwa [coefficient_eq_quotient hne]

end
end DiskCovering.N22.Lower.Energy.CosineIntegralRemainder
