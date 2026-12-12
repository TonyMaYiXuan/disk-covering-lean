module

public import DiskCovering.Energy.Analytic.SignedCircleTangent

@[expose] public section

/-!
# Whole-domain signed circle bounds without a Gram or PSD premise

Every negative scalar curvature is paid using the full displacement
interval of its own actual chord. Positive curvature is kept nonnegative.
The theorem uses one common angle assignment and does not introduce
independent minimizers for the individual pairs.

This gives a reusable purely scalar consumer. It is strictly weaker than
retaining the full curvature matrix, but the exact certificates that use it
have enough margin for this simpler inequality.
-/

namespace DiskCovering.Energy.Simplex.SignedCircleScalarCaps

open Set
open scoped BigOperators

noncomputable section

def intervalRadius (lo hi a : ℝ) : ℝ := max |lo-a| |hi-a|

theorem intervalRadius_nonneg (lo hi a : ℝ) : 0 ≤ intervalRadius lo hi a :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem abs_sub_le_intervalRadius {lo hi a x : ℝ}
    (hx : x ∈ Icc lo hi) : |x - a| ≤ intervalRadius lo hi a := by
  have hL := le_max_left |lo-a| |hi-a|
  have hR := le_max_right |lo-a| |hi-a|
  have hla := neg_abs_le (lo-a)
  have hra := le_abs_self (hi-a)
  apply abs_le.mpr
  constructor <;> dsimp [intervalRadius] <;> linarith [hx.1,hx.2]

/-- Paying a negative curvature is scalar; no matrix factorization occurs. -/
theorem signed_square_lower (m d radius : ℝ)
    (hr : 0≤radius) (hd : |d|≤radius) :
    -(max (-m) 0 * radius^2) ≤ m*d^2 := by
  have hd2 : d^2≤radius^2 := by
    have h := (sq_le_sq₀ (abs_nonneg d) hr).2 hd
    simpa only [sq_abs] using h
  by_cases hm : 0≤m
  · have hz : max (-m) 0=0 := max_eq_right (by linarith)
    rw [hz]
    simpa using mul_nonneg hm (sq_nonneg d)
  · have hneg : 0≤-m := by linarith
    have hz : max (-m) 0=-m := max_eq_left hneg
    rw [hz]
    have h := mul_le_mul_of_nonneg_left hd2 hneg
    nlinarith

def payment {E : Type*} [Fintype E] (lo hi a m : E→ℝ) : ℝ :=
  ∑ e, max (-m e) 0 * (intervalRadius (lo e) (hi e) (a e))^2

theorem payment_nonneg {E : Type*} [Fintype E] (lo hi a m : E→ℝ) :
    0≤payment lo hi a m := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (le_max_right _ _) (sq_nonneg _)

theorem quadratic_lower {E : Type*} [Fintype E] (lo hi a x m : E→ℝ)
    (hx : ∀ e, x e∈Icc (lo e) (hi e)) :
    -payment lo hi a m ≤ ∑ e, m e*(x e-a e)^2 := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun e _ => signed_square_lower (m e) (x e-a e)
      (intervalRadius (lo e) (hi e) (a e))
      (intervalRadius_nonneg _ _ _) (abs_sub_le_intervalRadius (hx e)))
  simpa only [payment,Finset.sum_neg_distrib] using hh

/-- This is a whole-interval circle-energy lower bound. The only finite
obligations left are scalar curvature/trigonometric/cost inequalities. -/
theorem lower_after_pair_caps {E : Type*} [Fintype E]
    (k lo hi a x m : E→ℝ)
    (ha : ∀ e, a e∈Icc (lo e) (hi e))
    (hx : ∀ e, x e∈Icc (lo e) (hi e))
    (hm : ∀ e, ∀ y∈Icc (lo e) (hi e),
      m e≤k e*Real.cos (2*Real.pi*y))
    (anchorLower linearLower piUpper : ℝ)
    (hanchor : anchorLower≤Analytic.SignedCircleTangent.pairSum k a)
    (hlinear : linearLower≤∑ e,
      4*Real.pi*k e*Real.sin (2*Real.pi*a e)*(x e-a e))
    (hpi : Real.pi≤piUpper) :
    anchorLower+linearLower-4*piUpper^2*payment lo hi a m ≤
      Analytic.SignedCircleTangent.pairSum k x := by
  exact Analytic.SignedCircleTangent.lower_after_remainders k lo hi a x m ha hx hm
    anchorLower linearLower (payment lo hi a m) piUpper hanchor hlinear
    (quadratic_lower lo hi a x m hx) (payment_nonneg lo hi a m) hpi

end
end DiskCovering.Energy.Simplex.SignedCircleScalarCaps
