module

public import DiskCovering.Energy.Analytic.AnchoredTaylor
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! A closed-interval scalar certificate for the divided Taylor remainder,
without division at zero. Near zero it uses the existing one-sided Taylor
bound. Elsewhere a checked tangent and the global cosine affine error cover
the complete interval. A binary tree covers both sides of every closed cut. -/
namespace DiskCovering.N27.Lower.Residual.ScalarRemainder
open Exact.Interval

def elementary (c s : Bounds) (lo hi : ℚ) : ℚ :=
  c.lo-max c.hi 0*(max |lo| |hi|)^2/12+
    min (-s.hi*hi/3) (-s.lo*lo/3)

theorem elementary_sound (c s : Bounds) (lo hi m a : ℚ)
    (hc : Contains c (Real.cos (a : ℝ))) (hs : Contains s (Real.sin (a : ℝ)))
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hm : m ≤ elementary c s lo hi)
    (t : ℝ) (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    (m : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder (a : ℝ) t := by
  have hT : |t| ≤ (max |lo| |hi| : ℚ) := absUpper_sound (a := ⟨lo,hi⟩) ht
  push_cast at hT
  have hlR : (lo : ℝ) ≤ 0 := by exact_mod_cast hlo
  have hhR : (0 : ℝ) ≤ hi := by exact_mod_cast hhi
  by_cases hsign : 0 ≤ Real.sin (a : ℝ)
  · have hp := Energy.Analytic.AnchoredTaylor.pair_lower_nonneg_sine hc.1 hc.2 hsign hs.2 hT ht.1 ht.2 hlR hhR
    have hq : m ≤ c.lo-max c.hi 0*(max |lo| |hi|)^2/12-s.hi*hi/3 := by
      have hh := min_le_left (-s.hi*hi/3) (-s.lo*lo/3)
      unfold elementary at hm
      linarith
    have hr : (m : ℝ) ≤ (c.lo : ℝ)-max (c.hi : ℝ) 0*(max |(lo : ℝ)| |(hi : ℝ)|)^2/12-
        (s.hi : ℝ)*(hi : ℝ)/3 := by exact_mod_cast hq
    exact (mul_le_mul_of_nonneg_right hr (sq_nonneg t)).trans hp
  · have hp := Energy.Analytic.AnchoredTaylor.pair_lower_nonpos_sine hc.1 hc.2 (lt_of_not_ge hsign).le hs.1 hT ht.1 ht.2 hlR hhR
    have hq : m ≤ c.lo-max c.hi 0*(max |lo| |hi|)^2/12-s.lo*lo/3 := by
      have hh := min_le_right (-s.hi*hi/3) (-s.lo*lo/3)
      unfold elementary at hm
      linarith
    have hr : (m : ℝ) ≤ (c.lo : ℝ)-max (c.hi : ℝ) 0*(max |(lo : ℝ)| |(hi : ℝ)|)^2/12-
        (s.lo : ℝ)*(lo : ℝ)/3 := by exact_mod_cast hq
    exact (mul_le_mul_of_nonneg_right hr (sq_nonneg t)).trans hp

def valueBounds (c s cq : Bounds) (m q : ℚ) : Bounds :=
  subBounds (subBounds (scaleBounds (subBounds c cq) 2) (scaleBounds s (2*q)))
    (pointBounds (m*q^2))

def derivativeBounds (s sq : Bounds) (m q : ℚ) : Bounds :=
  subBounds (scaleBounds (subBounds sq s) 2) (pointBounds (2*m*q))

def radius (lo hi q : ℚ) : ℚ := max |lo-q| |hi-q|

noncomputable def value (a m t : ℝ) : ℝ := Energy.Analytic.AnchoredTaylor.remainder a t-m*t^2
noncomputable def derivative (a m t : ℝ) : ℝ := 2*Real.sin (a+t)-2*Real.sin a-2*m*t

private theorem tangent_lower (a m q t : ℝ) :
    value a m q+derivative a m q*(t-q)-(1+m)*(t-q)^2 ≤ value a m t := by
  have he := (_root_.abs_le.mp (Energy.Analytic.TrigonometricQuadratic.affine_error (a+q) (t-q))).2
  have ha : a+q+(t-q)=a+t := by ring
  rw [ha, sq_abs] at he
  dsimp [Energy.Analytic.TrigonometricQuadratic.affine] at he
  dsimp [value, derivative, Energy.Analytic.AnchoredTaylor.remainder]
  nlinarith

theorem tangent_sound (c s cq sq : Bounds) (a m lo hi q : ℚ)
    (hc : Contains c (Real.cos (a : ℝ))) (hs : Contains s (Real.sin (a : ℝ)))
    (hcq : Exact.Interval.RationalTrig.checkCosRadian (a+q) cq.lo cq.hi = true)
    (hsq : Exact.Interval.RationalTrig.checkSinRadian (a+q) sq.lo sq.hi = true)
    (hfinite : radius lo hi q*absUpper (derivativeBounds s sq m q)+
      max (1+m) 0*(radius lo hi q)^2 ≤ (valueBounds c s cq m q).lo)
    (t : ℝ) (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    (m : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder (a : ℝ) t := by
  have hcos : Contains cq (Real.cos ((a : ℝ)+(q : ℝ))) := by
    simpa only [Contains, Rat.cast_add] using
      Exact.Interval.RationalTrig.cosRadianBounds_sound (a+q) cq.lo cq.hi hcq
  have hsin : Contains sq (Real.sin ((a : ℝ)+(q : ℝ))) := by
    simpa only [Contains, Rat.cast_add] using
      Exact.Interval.RationalTrig.sinRadianBounds_sound (a+q) sq.lo sq.hi hsq
  have hval : Contains (valueBounds c s cq m q) (value (a : ℝ) (m : ℝ) (q : ℝ)) := by
    have hh := subBounds_contains
      (subBounds_contains (scaleBounds_contains (subBounds_contains hc hcos) 2)
        (scaleBounds_contains hs (2*q))) (pointBounds_contains (m*q^2))
    have hvalue :
        (Real.cos (a : ℝ) - Real.cos ((a : ℝ) + (q : ℝ))) * ((2 : ℚ) : ℝ) -
          Real.sin (a : ℝ) * ((2*q : ℚ) : ℝ) - ((m*q^2 : ℚ) : ℝ) =
          value (a : ℝ) (m : ℝ) (q : ℝ) := by
      unfold value Energy.Analytic.AnchoredTaylor.remainder
      push_cast
      ring
    rw [hvalue] at hh
    exact hh
  have hder : Contains (derivativeBounds s sq m q) (derivative (a : ℝ) (m : ℝ) (q : ℝ)) := by
    have hh := subBounds_contains (scaleBounds_contains (subBounds_contains hsin hs) 2)
      (pointBounds_contains (2*m*q))
    have hderivative :
        (Real.sin ((a : ℝ) + (q : ℝ)) - Real.sin (a : ℝ)) * ((2 : ℚ) : ℝ) -
          ((2*m*q : ℚ) : ℝ) = derivative (a : ℝ) (m : ℝ) (q : ℝ) := by
      unfold derivative
      push_cast
      ring
    rw [hderivative] at hh
    exact hh
  have hshift : Contains (⟨lo-q,hi-q⟩ : Bounds) (t-(q : ℝ)) := by
    change ((lo - q : ℚ) : ℝ) ≤ t - (q : ℝ) ∧ t - (q : ℝ) ≤ ((hi - q : ℚ) : ℝ)
    simpa only [Rat.cast_sub] using
      And.intro (sub_le_sub_right ht.1 (q : ℝ)) (sub_le_sub_right ht.2 (q : ℝ))
  have hrad : |t-(q : ℝ)| ≤ (radius lo hi q : ℝ) := by
    simpa only [absUpper, radius] using absUpper_sound hshift
  have hr0 : (0 : ℝ) ≤ radius lo hi q := (abs_nonneg _).trans hrad
  have hprod : |derivative (a : ℝ) (m : ℝ) (q : ℝ)*(t-(q : ℝ))| ≤
      (absUpper (derivativeBounds s sq m q) : ℝ)*(radius lo hi q : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul (absUpper_sound hder) hrad (abs_nonneg _) (by exact_mod_cast absUpper_nonneg _)
  have hsq : (t-(q : ℝ))^2 ≤ (radius lo hi q : ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr0).2 hrad
  have hcoef : (1+(m : ℝ))*(t-(q : ℝ))^2 ≤ max (1+(m : ℝ)) 0*(radius lo hi q : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (le_max_right _ _))
  have hfiniteR : (radius lo hi q : ℝ)*(absUpper (derivativeBounds s sq m q) : ℝ)+
      max (1+(m : ℝ)) 0*(radius lo hi q : ℝ)^2 ≤ (valueBounds c s cq m q).lo := by exact_mod_cast hfinite
  have htangent := tangent_lower (a : ℝ) (m : ℝ) (q : ℝ) t
  have hprodlo := (_root_.abs_le.mp hprod).1
  have hvalueLo := hval.1
  change (m : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder (a : ℝ) t
  dsimp [value] at htangent hvalueLo
  linarith only [hfiniteR, hprodlo, hvalueLo, hcoef, htangent]

inductive Tree where
  | elementary
  | tangent (point : ℚ) (cosine sine : Bounds)
  | split (cut : ℚ) (left right : Tree)

def Tree.check (a m : ℚ) (c s : Bounds) (lo hi : ℚ) : Tree → Bool
  | .elementary => decide (m ≤ ScalarRemainder.elementary c s (min lo 0) (max hi 0))
  | .tangent q cq sq => Exact.Interval.RationalTrig.checkCosRadian (a+q) cq.lo cq.hi &&
      Exact.Interval.RationalTrig.checkSinRadian (a+q) sq.lo sq.hi &&
      decide (radius lo hi q*absUpper (derivativeBounds s sq m q)+
        max (1+m) 0*(radius lo hi q)^2 ≤ (valueBounds c s cq m q).lo)
  | .split cut left right => decide (lo ≤ cut ∧ cut ≤ hi) &&
      left.check a m c s lo cut && right.check a m c s cut hi

theorem Tree.sound (tree : Tree) (a m : ℚ) (c s : Bounds)
    (hc : Contains c (Real.cos (a : ℝ))) (hs : Contains s (Real.sin (a : ℝ))) :
    ∀ lo hi, tree.check a m c s lo hi = true → ∀ t : ℝ,
      (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ) →
      (m : ℝ)*t^2 ≤ Energy.Analytic.AnchoredTaylor.remainder (a : ℝ) t := by
  induction tree with
  | elementary =>
      intro lo hi h t ht
      have hm : m ≤ ScalarRemainder.elementary c s (min lo 0) (max hi 0) := by
        simpa only [Tree.check, decide_eq_true_eq] using h
      apply elementary_sound c s (min lo 0) (max hi 0) m a hc hs
        (min_le_right _ _) (le_max_right _ _) hm t
      exact ⟨(show ((min lo 0 : ℚ) : ℝ) ≤ (lo : ℝ) by exact_mod_cast min_le_left lo 0).trans ht.1,
        ht.2.trans (show (hi : ℝ) ≤ ((max hi 0 : ℚ) : ℝ) by exact_mod_cast le_max_left hi 0)⟩
  | tangent q cq sq =>
      intro lo hi h t ht
      have hh : Exact.Interval.RationalTrig.checkCosRadian (a+q) cq.lo cq.hi = true ∧
          Exact.Interval.RationalTrig.checkSinRadian (a+q) sq.lo sq.hi = true ∧
          radius lo hi q*absUpper (derivativeBounds s sq m q)+max (1+m) 0*(radius lo hi q)^2 ≤ (valueBounds c s cq m q).lo := by
        simpa only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
      exact tangent_sound c s cq sq a m lo hi q hc hs hh.1 hh.2.1 hh.2.2 t ht
  | split cut left right ihl ihr =>
      intro lo hi h t ht
      have hh : (lo ≤ cut ∧ cut ≤ hi) ∧ left.check a m c s lo cut = true ∧ right.check a m c s cut hi = true := by
        simpa only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
      by_cases hcut : t ≤ (cut : ℝ)
      · exact ihl lo cut hh.2.1 t ⟨ht.1,hcut⟩
      · exact ihr cut hi hh.2.2 t ⟨(lt_of_not_ge hcut).le,ht.2⟩

structure Certificate where
  coefficient : ℚ
  tree : Tree

end DiskCovering.N27.Lower.Residual.ScalarRemainder
