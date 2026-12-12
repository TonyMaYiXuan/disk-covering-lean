module

public import DiskCovering.Energy.Analytic.RadianCosineEnvelope
public import DiskCovering.Energy.Analytic.ConcaveSecantSupport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The stronger whole-arc Taylor remainder used by the three difficult
B14 six-wheel maps. Concavity of the first derivative proves that a
function stationary at the left endpoint has its minimum at an endpoint.
Thus the endpoint Taylor remainder gives a bound on the whole interval;
no sampling or unproved monotonicity of a divided difference is used. -/

namespace DiskCovering.N21.Lower.Residual.WholeArc

open Set

theorem min_of_concave_derivative {f g : ℝ → ℝ} {a b x : ℝ}
    (hd : ∀ y, HasDerivAt f (g y) y)
    (hg : ConcaveOn ℝ (Icc a b) g) (hga : g a = 0)
    (hend : f a ≤ f b) (hx : a ≤ x ∧ x ≤ b) : f a ≤ f x := by
  by_cases heq : x = a
  · rw [heq]
  have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm heq)
  have hcont : Continuous f :=
    (show Differentiable ℝ f from fun y => (hd y).differentiableAt).continuous
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  by_cases hsign : 0 ≤ g x
  · have hnonneg (y : ℝ) (hy : y ∈ Icc a x) : 0 ≤ g y := by
      by_cases hya : y = a
      · simp [hya, hga]
      by_cases hyx : y = x
      · simpa [hyx] using hsign
      have hay : a < y := lt_of_le_of_ne hy.1 (Ne.symm hya)
      have hyx' : y < x := lt_of_le_of_ne hy.2 hyx
      have ht := Energy.Analytic.ConcaveSecantSupport.three_point hg ha ⟨hx.1,hx.2⟩ hay hyx'
      rw [hga] at ht
      have hp := mul_nonneg (sub_nonneg.mpr hy.1) hsign
      have hden : 0 < x - a := sub_pos.mpr hax
      nlinarith
    have hmono : MonotoneOn f (Icc a x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a x) hcont.continuousOn
        (fun y _ => (hd y).hasDerivWithinAt)
        (fun y hy => hnonneg y (interior_subset hy))
    exact hmono ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1
  · have hnegative : g x < 0 := lt_of_not_ge hsign
    have hnonpos (y : ℝ) (hy : y ∈ Icc x b) : g y ≤ 0 := by
      by_cases hyx : y = x
      · simpa [hyx] using hnegative.le
      have hxy : x < y := lt_of_le_of_ne hy.1 (Ne.symm hyx)
      have ht := Energy.Analytic.ConcaveSecantSupport.three_point hg ha
        ⟨hx.1.trans hy.1,hy.2⟩ hax hxy
      rw [hga] at ht
      have hp := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hx.1.trans hy.1)) hnegative.le
      have hden : 0 < x - a := sub_pos.mpr hax
      nlinarith
    have hanti : AntitoneOn f (Icc x b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x b) hcont.continuousOn
        (fun y _ => (hd y).hasDerivWithinAt)
        (fun y hy => hnonpos y (interior_subset hy))
    exact hend.trans (hanti ⟨le_rfl,hx.2⟩ ⟨hx.2,le_rfl⟩ hx.2)

private noncomputable def difference (a m y : ℝ) : ℝ :=
  1 - Real.cos y - Real.sin a * (y - a) - (m / 2) * (y - a)^2

private noncomputable def differenceDeriv (a m y : ℝ) : ℝ :=
  Real.sin y - Real.sin a - m * (y - a)

private theorem derivative (a m y : ℝ) :
    HasDerivAt (difference a m) (differenceDeriv a m y) y := by
  have hbase := (hasDerivAt_id y).sub_const a
  have h := ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).sub
    (hbase.const_mul (Real.sin a)) |>.sub ((hbase.pow 2).const_mul (m / 2))
  convert h using 1
  all_goals first | rfl | (simp [differenceDeriv, pow_one]; ring)

private theorem secondDerivative (a m y : ℝ) :
    HasDerivAt (differenceDeriv a m) (Real.cos y - m) y := by
  have h := ((Real.hasDerivAt_sin y).sub_const (Real.sin a)).sub
    (((hasDerivAt_id y).sub_const a).const_mul m)
  convert h using 1
  all_goals first | rfl | simp

/-- A single endpoint remainder and the curvature at the reference prove
the Taylor lower bound for every x between zero and the endpoint. -/
theorem lower_of_endpoint {a b x m : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hx : 0 ≤ x ∧ x ≤ b) (hm : m ≤ Real.cos a)
    (hend : 1 - Real.cos a + Real.sin a * (b - a) +
      (m / 2) * (b - a)^2 ≤ 1 - Real.cos b) :
    1 - Real.cos a + Real.sin a * (x - a) +
      (m / 2) * (x - a)^2 ≤ 1 - Real.cos x := by
  by_cases hxa : x ≤ a
  · apply Energy.Analytic.RadianCosineEnvelope.oneSubCos_ge_tangent_of_interval_curvature
      (lo := 0) (hi := a) ha le_rfl hx.1 hxa
    intro y hy
    exact hm.trans (Real.cos_le_cos_of_nonneg_of_le_pi hy.1
      (hab.trans hb) hy.2)
  · have hax : a ≤ x := (lt_of_not_ge hxa).le
    have hcont : ContinuousOn (differenceDeriv a m) (Icc a b) :=
      (show Differentiable ℝ (differenceDeriv a m) from
        fun y => (secondDerivative a m y).differentiableAt).continuous.continuousOn
    have hconc : ConcaveOn ℝ (Icc a b) (differenceDeriv a m) := by
      apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) hcont
        (fun y _ => (secondDerivative a m y).hasDerivWithinAt)
        (fun y _ => ((Real.hasDerivAt_cos y).sub_const m).hasDerivWithinAt)
      intro y hy
      have hy' : y ∈ Icc a b := interior_subset hy
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
        (ha.trans hy'.1) (hy'.2.trans hb))
    have hends : difference a m a ≤ difference a m b := by
      dsimp [difference]
      nlinarith
    have hmin := min_of_concave_derivative
      (fun y => derivative a m y) hconc
      (by simp [differenceDeriv]) hends ⟨hax,hx.2⟩
    dsimp [difference] at hmin
    nlinarith

theorem universal {a x m : ℝ} (hm : m ≤ -1) :
    1 - Real.cos a + Real.sin a * (x - a) +
      (m / 2) * (x - a)^2 ≤ 1 - Real.cos x := by
  apply Energy.Analytic.RadianCosineEnvelope.oneSubCos_ge_tangent_of_interval_curvature
    (lo := min a x) (hi := max a x)
    (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  intro y _
  exact hm.trans (Real.neg_one_le_cos y)

end DiskCovering.N21.Lower.Residual.WholeArc
