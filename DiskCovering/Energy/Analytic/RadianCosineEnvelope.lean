module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! A reusable affine lower envelope for `1 - cos` on a closed interval.

The interval curvature premise is the only geometric input.  The result
combines the tangent estimate at an anchor with a certified slope error and
a radius bound for the distance from that anchor.
-/

namespace DiskCovering.Energy.Analytic.RadianCosineEnvelope

open Set
noncomputable section

private def tangentDifference (a m x : ℝ) : ℝ :=
  1 - Real.cos x - Real.sin a * (x - a) - (m / 2) * (x - a)^2

private def tangentDifferenceDeriv (a m x : ℝ) : ℝ :=
  Real.sin x - Real.sin a - (m / 2) * (2 * (x - a))

private lemma tangentDifference_hasDeriv (a m x : ℝ) :
    HasDerivAt (tangentDifference a m) (tangentDifferenceDeriv a m x) x := by
  have hbase : HasDerivAt (fun y : ℝ => y - a) 1 x :=
    (hasDerivAt_id x).sub_const a
  have hlin := hbase.const_mul (Real.sin a)
  have hquad := (hbase.pow 2).const_mul (m / 2)
  have h := ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).sub hlin |>.sub hquad
  convert h using 1
  all_goals first | rfl | simp [tangentDifferenceDeriv, pow_one]

private lemma tangentDifferenceDeriv_hasDeriv (a m x : ℝ) :
    HasDerivAt (tangentDifferenceDeriv a m) (Real.cos x - m) x := by
  have hbase : HasDerivAt (fun y : ℝ => y - a) 1 x :=
    (hasDerivAt_id x).sub_const a
  have hdouble := hbase.const_mul (2 : ℝ)
  have hquad := hdouble.const_mul (m / 2)
  have hconst : HasDerivAt (fun _ : ℝ => Real.sin a) 0 x :=
    hasDerivAt_const x (Real.sin a)
  have h := ((Real.hasDerivAt_sin x).sub hconst).sub hquad
  convert h using 1
  all_goals first | rfl | simp

/-- If `cos` is bounded below by `m` throughout a closed interval, then
`1 - cos` lies above its anchor tangent with quadratic curvature `m`.
The anchor and target may be either endpoints of the interval.
-/
theorem oneSubCos_ge_tangent_of_interval_curvature
    {lo hi a x m : ℝ}
    (hlo : lo ≤ a) (hau : a ≤ hi) (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hcurv : ∀ y ∈ Icc lo hi, m ≤ Real.cos y) :
    1 - Real.cos a + Real.sin a * (x - a) + (m / 2) * (x - a)^2 ≤
      1 - Real.cos x := by
  let f : ℝ → ℝ := tangentDifference a m
  let f' : ℝ → ℝ := tangentDifferenceDeriv a m
  have hdf y : HasDerivAt f (f' y) y := tangentDifference_hasDeriv a m y
  have hddf y : HasDerivAt f' (Real.cos y - m) y :=
    tangentDifferenceDeriv_hasDeriv a m y
  have hcont : ContinuousOn f (Icc lo hi) :=
    (show Differentiable ℝ f from fun y => (hdf y).differentiableAt).continuous.continuousOn
  have hconv : ConvexOn ℝ (Icc lo hi) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont
      (fun y _ => (hdf y).hasDerivWithinAt)
      (fun y _ => (hddf y).hasDerivWithinAt)
      (fun y hy => by
        have hc := hcurv y (interior_subset hy)
        exact sub_nonneg.mpr hc)
  have ha : a ∈ Icc lo hi := ⟨hlo, hau⟩
  have hx : x ∈ Icc lo hi := ⟨hxlo, hxhi⟩
  have hderiv : HasDerivAt f 0 a := by
    simpa [f, f', tangentDifferenceDeriv] using hdf a
  have hminimum : f a ≤ f x := by
    by_cases hax : a < x
    · have hs := hconv.le_slope_of_hasDerivAt ha hx hax hderiv
      rw [slope_def_field] at hs
      have hq := (div_nonneg_iff.mp (by simpa using hs))
      rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
      · dsimp [f] at hnum
        linarith
      · have hd : 0 < x - a := sub_pos.mpr hax
        exact False.elim ((not_le_of_gt hd) hden)
    · by_cases hxa : x < a
      · have hs := hconv.slope_le_of_hasDerivAt hx ha hxa hderiv
        rw [slope_def_field] at hs
        have hq := (div_nonpos_iff.mp (by simpa using hs))
        rcases hq with ⟨_, hden⟩ | ⟨hnum, _⟩
        · have hd : 0 < a - x := sub_pos.mpr hxa
          exact False.elim ((not_le_of_gt hd) hden)
        · dsimp [f] at hnum
          linarith
      · have hEq : x = a := le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa)
        simp [f, hEq]
  dsimp [f, tangentDifference] at hminimum ⊢
  linarith

/-- Certified affine lower envelope for `1 - cos`.

`fl` is a lower bound at the anchor, `s0` approximates the anchor slope with
error `eps`, and `h` bounds the distance to the anchor.  The interval
curvature bound is used on the full closed interval, so the theorem also
applies when the anchor or target lies on its boundary.
-/
theorem affine_lower_bound
    {lo hi a x h fl s0 eps m : ℝ}
    (hlo : lo ≤ a) (hau : a ≤ hi) (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hcurv : ∀ y ∈ Icc lo hi, m ≤ Real.cos y)
    (hh : 0 ≤ h) (hdist : |x - a| ≤ h)
    (hfl : fl ≤ 1 - Real.cos a)
    (hslope : |Real.sin a - s0| ≤ eps) (heps : 0 ≤ eps)
    (hm : m ≤ 0) :
    s0 * x + (fl - s0 * a - eps * h + m * h^2 / 2) ≤ 1 - Real.cos x := by
  have htangent := oneSubCos_ge_tangent_of_interval_curvature
    hlo hau hxlo hxhi hcurv
  have hproduct : |(Real.sin a - s0) * (x - a)| ≤ eps * h := by
    calc
      |(Real.sin a - s0) * (x - a)| =
          |Real.sin a - s0| * |x - a| := abs_mul _ _
      _ ≤ eps * h := mul_le_mul hslope hdist (abs_nonneg _) heps
  have hlinear : s0 * (x - a) - eps * h ≤ Real.sin a * (x - a) := by
    have hp := (abs_le.mp hproduct).1
    nlinarith [hp]
  have hdist_sq : (x - a)^2 ≤ h^2 := by
    have habs := (sq_le_sq₀ (abs_nonneg (x - a)) hh).2 hdist
    simpa [sq_abs] using habs
  have hquadratic : m * h^2 / 2 ≤ m * (x - a)^2 / 2 := by
    have hmul := mul_le_mul_of_nonpos_left hdist_sq hm
    linarith
  have hbase : fl + s0 * (x - a) - eps * h + m * h^2 / 2 ≤
      1 - Real.cos x := by
    have hanchor : fl ≤ 1 - Real.cos a := hfl
    have hcurved : m * h^2 / 2 ≤ (m / 2) * (x - a)^2 := by
      nlinarith [hquadratic]
    linarith
  have hrewrite : s0 * x + (fl - s0 * a - eps * h + m * h^2 / 2) =
      fl + s0 * (x - a) - eps * h + m * h^2 / 2 := by ring
  rw [hrewrite]
  exact hbase


end
end DiskCovering.Energy.Analytic.RadianCosineEnvelope
