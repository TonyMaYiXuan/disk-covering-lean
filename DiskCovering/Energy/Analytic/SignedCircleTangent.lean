module

public import DiskCovering.Energy.Analytic.CosineCurvature
public import DiskCovering.Energy.Graph.AffineSchurChord

@[expose] public section

/-!
# Whole-interval tangents for signed circle responses

The off-diagonal coefficients of a composed Schur response may be signed.
This file therefore bounds `k*cos` on the entire interval, rather than
multiplying a cosine lower bound by a coefficient of unknown sign.

The anchor is arbitrary. The linear term is retained and must be paid;
floating-point stationarity is never used as an equality. Summing the
pairwise inequalities uses one common angle vector.
-/

namespace DiskCovering.Energy.Analytic.SignedCircleTangent

open Set
open scoped BigOperators

def checkCosineUpper (lo hi upper : ℚ) : Bool :=
  (decide (0≤lo ∧ lo≤hi ∧ hi≤1) &&
    Exact.Interval.RationalTrig.checkCosTurn lo (-2) upper) &&
    Exact.Interval.RationalTrig.checkCosTurn hi (-2) upper

/-- On a complete subinterval of one turn, the cosine maximum is at one
of its endpoints. This is needed when a response coefficient is negative. -/
theorem checkCosineUpper_sound (lo hi upper : ℚ)
    (h : checkCosineUpper lo hi upper=true)
    {x : ℝ} (hx : (lo : ℝ)≤x ∧ x≤(hi : ℝ)) :
    Real.cos (2*Real.pi*x)≤(upper : ℝ) := by
  have hh : (decide (0≤lo ∧ lo≤hi ∧ hi≤1)=true ∧
      Exact.Interval.RationalTrig.checkCosTurn lo (-2) upper=true) ∧
      Exact.Interval.RationalTrig.checkCosTurn hi (-2) upper=true := by
    simpa only [checkCosineUpper,Bool.and_eq_true] using h
  have hb : 0≤lo ∧ lo≤hi ∧ hi≤1 := of_decide_eq_true hh.1.1
  have hL := (Exact.Interval.RationalTrig.cosTurnBounds_sound lo (-2) upper hh.1.2).2
  have hR := (Exact.Interval.RationalTrig.cosTurnBounds_sound hi (-2) upper hh.2).2
  by_cases hm : x≤1/2
  · have hlo : (0 : ℝ)≤lo := by exact_mod_cast hb.1
    exact (DiskCovering.Energy.Analytic.CosineCurvature.turn_antitone hlo hx.1 hm).trans hL
  · have hhi : (hi : ℝ)≤1 := by exact_mod_cast hb.2.2
    exact (DiskCovering.Energy.Analytic.CosineCurvature.turn_monotone (lt_of_not_ge hm).le hx.2 hhi).trans hR

noncomputable section

private def difference (k a m x : ℝ) : ℝ :=
  k*(1-Real.cos x)-k*Real.sin a*(x-a)-(m/2)*(x-a)^2

private def differenceDeriv (k a m x : ℝ) : ℝ :=
  k*Real.sin x-k*Real.sin a-m*(x-a)

private theorem difference_hasDeriv (k a m x : ℝ) :
    HasDerivAt (difference k a m) (differenceDeriv k a m x) x := by
  have hbase : HasDerivAt (fun y : ℝ => y-a) 1 x :=
    (hasDerivAt_id x).sub_const a
  have h0 := ((hasDerivAt_const x (1 : ℝ)).sub
    (Real.hasDerivAt_cos x)).const_mul k
  have h1 := hbase.const_mul (k*Real.sin a)
  have h2 := (hbase.pow 2).const_mul (m/2)
  convert (h0.sub h1).sub h2 using 1 <;>
    (simp [differenceDeriv, pow_one]) <;> first | rfl | ring

private theorem differenceDeriv_hasDeriv (k a m x : ℝ) :
    HasDerivAt (differenceDeriv k a m) (k*Real.cos x-m) x := by
  have hbase : HasDerivAt (fun y : ℝ => y-a) 1 x :=
    (hasDerivAt_id x).sub_const a
  convert (((Real.hasDerivAt_sin x).const_mul k).sub_const
    (k*Real.sin a)).sub (hbase.const_mul m) using 1 <;>
    first | rfl | simp

/-- A full-interval second-derivative minorant for either sign of k. -/
theorem signed_pair_tangent {lo hi a x k m : ℝ}
    (ha : a ∈ Icc lo hi) (hx : x ∈ Icc lo hi)
    (hcurv : ∀ y ∈ Icc lo hi, m ≤ k*Real.cos y) :
    2*k*(1-Real.cos a)+2*k*Real.sin a*(x-a)+m*(x-a)^2 ≤
      2*k*(1-Real.cos x) := by
  let f : ℝ → ℝ := difference k a m
  let f' : ℝ → ℝ := differenceDeriv k a m
  have hd y : HasDerivAt f (f' y) y := difference_hasDeriv k a m y
  have hdd y : HasDerivAt f' (k*Real.cos y-m) y :=
    differenceDeriv_hasDeriv k a m y
  have hcont : ContinuousOn f (Icc lo hi) :=
    (show Differentiable ℝ f from fun y => (hd y).differentiableAt).continuous.continuousOn
  have hconv : ConvexOn ℝ (Icc lo hi) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y _ => (hdd y).hasDerivWithinAt)
      (fun y hy => sub_nonneg.mpr (hcurv y (interior_subset hy)))
  have hzero : HasDerivAt f 0 a := by
    simpa [f,f',differenceDeriv] using hd a
  have hmin : f a ≤ f x := by
    rcases lt_trichotomy a x with hax | hax | hxa
    · have hs := hconv.le_slope_of_hasDerivAt ha hx hax hzero
      rw [slope_def_field] at hs
      have hden : 0 < x-a := sub_pos.mpr hax
      have hh : 0 ≤ (f x-f a)/(x-a) := by simpa using hs
      have hn := (le_div_iff₀ hden).mp hh
      linarith
    · simp [hax]
    · have hs := hconv.slope_le_of_hasDerivAt hx ha hxa hzero
      rw [slope_def_field] at hs
      have hden : 0 < a-x := sub_pos.mpr hxa
      have hh : (f a-f x)/(a-x) ≤ 0 := by simpa using hs
      have hn := (div_le_iff₀ hden).mp hh
      linarith
  dsimp [f,difference] at hmin
  nlinarith

/-- Rational curvature coefficients can be kept free of the common
positive factor 4π² when the input angles are measured in turns. -/
theorem signed_turn_tangent {lo hi a x k m : ℝ}
    (ha : a ∈ Icc lo hi) (hx : x ∈ Icc lo hi)
    (hcurv : ∀ y ∈ Icc lo hi, m ≤ k*Real.cos (2*Real.pi*y)) :
    2*k*(1-Real.cos (2*Real.pi*a))+
      4*Real.pi*k*Real.sin (2*Real.pi*a)*(x-a)+
      4*Real.pi^2*m*(x-a)^2 ≤
    2*k*(1-Real.cos (2*Real.pi*x)) := by
  have hp : 0 < 2*Real.pi := by positivity
  have ha' : 2*Real.pi*a ∈ Icc (2*Real.pi*lo) (2*Real.pi*hi) :=
    ⟨mul_le_mul_of_nonneg_left ha.1 hp.le,
      mul_le_mul_of_nonneg_left ha.2 hp.le⟩
  have hx' : 2*Real.pi*x ∈ Icc (2*Real.pi*lo) (2*Real.pi*hi) :=
    ⟨mul_le_mul_of_nonneg_left hx.1 hp.le,
      mul_le_mul_of_nonneg_left hx.2 hp.le⟩
  have hc : ∀ y ∈ Icc (2*Real.pi*lo) (2*Real.pi*hi), m ≤ k*Real.cos y := by
    intro y hy
    have hz : y/(2*Real.pi) ∈ Icc lo hi := by
      constructor
      · apply (le_div_iff₀ hp).2
        nlinarith [hy.1]
      · apply (div_le_iff₀ hp).2
        nlinarith [hy.2]
    have hh := hcurv (y/(2*Real.pi)) hz
    have he : 2*Real.pi*(y/(2*Real.pi))=y := by field_simp [ne_of_gt hp]
    simpa only [he] using hh
  have hh := signed_pair_tangent ha' hx' hc
  convert hh using 1; ring

/-- Select the correct endpoint of a certified cosine interval. -/
def signedCurvature (k lower upper : ℝ) : ℝ :=
  if 0 ≤ k then k*lower else k*upper

theorem signedCurvature_le {k lower upper c : ℝ}
    (hlower : lower ≤ c) (hupper : c ≤ upper) :
    signedCurvature k lower upper ≤ k*c := by
  unfold signedCurvature
  split_ifs with hk
  · exact mul_le_mul_of_nonneg_left hlower hk
  · exact mul_le_mul_of_nonpos_left hupper (lt_of_not_ge hk).le

def pairSum {E : Type*} [Fintype E] (k x : E → ℝ) : ℝ :=
  ∑ e, 2*k e*(1-Real.cos (2*Real.pi*x e))

/-- All pair displacements come from the same actual angle assignment.
No stationarity premise occurs and no linear term is discarded. -/
theorem pair_sum_lower {E : Type*} [Fintype E]
    (k lo hi a x m : E → ℝ)
    (ha : ∀ e, a e ∈ Icc (lo e) (hi e))
    (hx : ∀ e, x e ∈ Icc (lo e) (hi e))
    (hm : ∀ e, ∀ y ∈ Icc (lo e) (hi e),
      m e ≤ k e*Real.cos (2*Real.pi*y)) :
    pairSum k a+
      ∑ e, 4*Real.pi*k e*Real.sin (2*Real.pi*a e)*(x e-a e)+
      4*Real.pi^2*(∑ e, m e*(x e-a e)^2) ≤ pairSum k x := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => signed_turn_tangent (ha e) (hx e) (hm e))
  simpa only [Finset.sum_add_distrib,pairSum,Finset.mul_sum,mul_assoc] using hh

/-- Exact scalar accounting after a positive quadratic part has been
discarded. `linearLower` includes every KKT or rounding residual. -/
theorem lower_after_remainders {E : Type*} [Fintype E]
    (k lo hi a x m : E → ℝ)
    (ha : ∀ e, a e ∈ Icc (lo e) (hi e))
    (hx : ∀ e, x e ∈ Icc (lo e) (hi e))
    (hm : ∀ e, ∀ y ∈ Icc (lo e) (hi e),
      m e ≤ k e*Real.cos (2*Real.pi*y))
    (anchorLower linearLower negativeUpper piUpper : ℝ)
    (hanchor : anchorLower ≤ pairSum k a)
    (hlinear : linearLower ≤
      ∑ e, 4*Real.pi*k e*Real.sin (2*Real.pi*a e)*(x e-a e))
    (hnegative : -negativeUpper ≤ ∑ e, m e*(x e-a e)^2)
    (hnegative0 : 0 ≤ negativeUpper)
    (hpi : Real.pi ≤ piUpper) :
    anchorLower+linearLower-4*piUpper^2*negativeUpper ≤ pairSum k x := by
  have hh := pair_sum_lower k lo hi a x m ha hx hm
  have hp2 : Real.pi^2 ≤ piUpper^2 :=
    (sq_le_sq₀ Real.pi_pos.le (Real.pi_pos.le.trans hpi)).2 hpi
  have hquad := mul_le_mul_of_nonneg_left hnegative
    (show 0 ≤ 4*Real.pi^2 by positivity)
  have hpay := mul_le_mul_of_nonneg_right hp2 hnegative0
  nlinarith

end
end DiskCovering.Energy.Analytic.SignedCircleTangent
