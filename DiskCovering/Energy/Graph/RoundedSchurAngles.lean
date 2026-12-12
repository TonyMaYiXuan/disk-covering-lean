module

public import DiskCovering.Energy.Analytic.CosineCurvature
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Whole-turn affine bounds for a signed chord energy

The three pieces are the fixed curvature regions of the circle, not boxes
in the multivariate angle domain.  In a convex piece a certified tangent
is used; in a concave piece the two endpoints suffice by concavity.
Positive and negative response coefficients are both accepted.  Every
sine, cosine and slope enclosure is checked by exact rational arithmetic.
-/

namespace DiskCovering.Energy.Graph.RoundedSchurAngles

open scoped BigOperators
open Set Exact.Interval

inductive Region where
  | first
  | middle
  | last
  deriving DecidableEq, Repr, Inhabited

def Region.lo : Region → ℚ
  | .first => 0
  | .middle => 1/4
  | .last => 3/4

def Region.hi : Region → ℚ
  | .first => 1/4
  | .middle => 3/4
  | .last => 1

def convexSign (r : Region) (k : ℚ) : Bool :=
  if r = .middle then decide (k ≤ 0) else decide (0 ≤ k)

noncomputable def energy (k x : ℝ) : ℝ :=
  2*k*(1-Real.cos (2*Real.pi*x))

noncomputable def derivative (k x : ℝ) : ℝ :=
  4*Real.pi*k*Real.sin (2*Real.pi*x)

private theorem energy_hasDeriv (k x : ℝ) :
    HasDerivAt (energy k) (derivative k x) x := by
  have hi : HasDerivAt (fun y : ℝ => 2*Real.pi*y) (2*Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2*Real.pi)
  have hc := (Real.hasDerivAt_cos (2*Real.pi*x)).comp x hi
  have h := ((hasDerivAt_const x (1 : ℝ)).sub hc).const_mul (2*k)
  have he : 2*k*(0 - (-Real.sin (2*Real.pi*x)*(2*Real.pi))) = derivative k x := by
    unfold derivative
    ring
  rw [← he]
  exact h

private theorem derivative_hasDeriv (k x : ℝ) :
    HasDerivAt (derivative k) (8*Real.pi^2*k*Real.cos (2*Real.pi*x)) x := by
  have hi : HasDerivAt (fun y : ℝ => 2*Real.pi*y) (2*Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2*Real.pi)
  have hs := (Real.hasDerivAt_sin (2*Real.pi*x)).comp x hi
  have he : 4*Real.pi*k*(Real.cos (2*Real.pi*x)*(2*Real.pi)) =
      8*Real.pi^2*k*Real.cos (2*Real.pi*x) := by ring
  rw [← he]
  exact hs.const_mul (4*Real.pi*k)

private theorem cos_first {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/4)) :
    0 ≤ Real.cos (2*Real.pi*x) := by
  have h := Analytic.CosineCurvature.turn_antitone hx.1 hx.2 (by norm_num : (1/4 : ℝ) ≤ 1/2)
  have he : 2*Real.pi*(1/4 : ℝ) = Real.pi/2 := by ring
  simpa only [he, Real.cos_pi_div_two] using h

private theorem cos_middle {x : ℝ} (hx : x ∈ Icc (1/4 : ℝ) (3/4)) :
    Real.cos (2*Real.pi*x) ≤ 0 := by
  have hhalf {y : ℝ} (hy : y ∈ Icc (1/4 : ℝ) (1/2)) :
      Real.cos (2*Real.pi*y) ≤ 0 := by
    have h := Analytic.CosineCurvature.turn_antitone (by norm_num : (0 : ℝ) ≤ 1/4) hy.1 hy.2
    have he : 2*Real.pi*(1/4 : ℝ) = Real.pi/2 := by ring
    simpa only [he, Real.cos_pi_div_two] using h
  by_cases hh : x ≤ 1/2
  · exact hhalf ⟨hx.1, hh⟩
  · have hy := hhalf (y := 1-x) ⟨by linarith [hx.2], by linarith⟩
    simpa only [Analytic.CosineCurvature.turn_reflect] using hy

private theorem cos_last {x : ℝ} (hx : x ∈ Icc (3/4 : ℝ) (1 : ℝ)) :
    0 ≤ Real.cos (2*Real.pi*x) := by
  have h := cos_first (x := 1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa only [Analytic.CosineCurvature.turn_reflect] using h

private theorem convex_region (r : Region) (k : ℝ)
    (hk : if r = .middle then k ≤ 0 else 0 ≤ k) :
    ConvexOn ℝ (Icc (r.lo : ℝ) r.hi) (energy k) := by
  have hcont : ContinuousOn (energy k) (Icc (r.lo : ℝ) r.hi) :=
    (show Differentiable ℝ (energy k) from
      fun x => (energy_hasDeriv k x).differentiableAt).continuous.continuousOn
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont
    (fun x _ => (energy_hasDeriv k x).hasDerivWithinAt)
    (fun x _ => (derivative_hasDeriv k x).hasDerivWithinAt)
  intro x hx
  have hx' := interior_subset hx
  have hkc : 0 ≤ k * Real.cos (2*Real.pi*x) := by
    cases r with
    | first =>
        have hk' : 0 ≤ k := by simpa using hk
        exact mul_nonneg hk' (cos_first (by simpa [Region.lo, Region.hi] using hx'))
    | middle =>
        have hk' : k ≤ 0 := by simpa using hk
        exact mul_nonneg_of_nonpos_of_nonpos hk'
          (cos_middle (by simpa [Region.lo, Region.hi] using hx'))
    | last =>
        have hk' : 0 ≤ k := by simpa using hk
        exact mul_nonneg hk' (cos_last (by simpa [Region.lo, Region.hi] using hx'))
  have hf : (0 : ℝ) ≤ 8*Real.pi^2 := by positivity
  nlinarith [mul_nonneg hf hkc]

private theorem concave_region (r : Region) (k : ℝ)
    (hk : if r = .middle then 0 ≤ k else k ≤ 0) :
    ConcaveOn ℝ (Icc (r.lo : ℝ) r.hi) (energy k) := by
  have hn : if r = .middle then -k ≤ 0 else 0 ≤ -k := by
    split_ifs at hk ⊢ <;> linarith
  have hc := convex_region r (-k) hn
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hh := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul, energy] at hh ⊢
  nlinarith

private theorem convex_tangent {S : Set ℝ} {F : ℝ → ℝ}
    (hF : ConvexOn ℝ S F) {a x d : ℝ}
    (ha : a ∈ S) (hx : x ∈ S) (hd : HasDerivAt F d a) :
    F a + d*(x-a) ≤ F x := by
  by_cases hax : a < x
  · have hs := hF.le_slope_of_hasDerivAt ha hx hax hd
    rw [slope_def_field] at hs
    have hmul := (le_div_iff₀ (sub_pos.mpr hax)).mp hs
    linarith
  · by_cases hxa : x < a
    · have hs := hF.slope_le_of_hasDerivAt hx ha hxa hd
      rw [slope_def_field] at hs
      have hmul := (div_le_iff₀ (sub_pos.mpr hxa)).mp hs
      nlinarith
    · have he : x = a := le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa)
      simp [he]

private theorem affine_below_concave {S : Set ℝ} {F : ℝ → ℝ}
    (hF : ConcaveOn ℝ S F) {lo hi x s b : ℝ}
    (hlo : lo ∈ S) (hhi : hi ∈ S) (hx : lo ≤ x ∧ x ≤ hi)
    (hl : s*lo+b ≤ F lo) (hh : s*hi+b ≤ F hi) :
    s*x+b ≤ F x := by
  by_cases hlt : lo < hi
  · have hden : 0 < hi-lo := sub_pos.mpr hlt
    let a := (hi-x)/(hi-lo)
    let c := (x-lo)/(hi-lo)
    have ha : 0 ≤ a := div_nonneg (by linarith [hx.2]) hden.le
    have hc : 0 ≤ c := div_nonneg (by linarith [hx.1]) hden.le
    have hac : a+c=1 := by dsimp [a,c]; field_simp [ne_of_gt hden]; ring
    have hpoint : a*lo+c*hi=x := by dsimp [a,c]; field_simp [ne_of_gt hden]; ring
    have hf := hF.2 hlo hhi ha hc hac
    simp only [smul_eq_mul] at hf
    rw [hpoint] at hf
    have hl' := mul_le_mul_of_nonneg_left hl ha
    have hh' := mul_le_mul_of_nonneg_left hh hc
    have he : a*(s*lo+b)+c*(s*hi+b)=s*x+b := by
      calc
        _ = s*(a*lo+c*hi)+b*(a+c) := by ring
        _ = s*x+b := by rw [hpoint,hac]; ring
    linarith
  · have he : x=lo := by linarith [hx.1,hx.2]
    simpa [he] using hl

structure Sample where
  argument : ℚ
  sine : Bounds
  cosine : Bounds
  deriving DecidableEq, Repr

def Sample.check (t : Sample) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn t.argument t.sine.lo t.sine.hi &&
  Exact.Interval.RationalTrig.checkCosTurn t.argument t.cosine.lo t.cosine.hi

theorem Sample.sound (t : Sample) (h : t.check = true) :
    Contains t.sine (Real.sin (2*Real.pi*t.argument)) ∧
      Contains t.cosine (Real.cos (2*Real.pi*t.argument)) := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hs,
    Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc⟩

def valueBounds (k : ℚ) (t : Sample) : Bounds :=
  scaleBounds (subBounds (pointBounds 1) t.cosine) (2*k)

def slopeBounds (k : ℚ) (t : Sample) : Bounds :=
  scaleBounds (mulBounds Exact.Interval.ScalarTrigInterval.piBounds t.sine) (4*k)

theorem valueBounds_sound (k : ℚ) (t : Sample) (h : t.check = true) :
    Contains (valueBounds k t) (energy k t.argument) := by
  have hc := (t.sound h).2
  have hv := scaleBounds_contains
    (subBounds_contains (pointBounds_contains 1) hc) (2*k)
  convert hv using 1 <;> simp [valueBounds,energy]; ring

theorem slopeBounds_sound (k : ℚ) (t : Sample) (h : t.check = true) :
    Contains (slopeBounds k t) (derivative k t.argument) := by
  have hs := (t.sound h).1
  have hv := scaleBounds_contains
    (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hs) (4*k)
  convert hv using 1 <;> simp [slopeBounds,derivative]; ring

structure Piece where
  /-- Used only for a convex piece. -/
  tangent : Sample
  /-- Used only for a concave piece. -/
  left : Sample
  right : Sample
  deriving DecidableEq, Repr

def tangentPayment (k slope lo hi : ℚ) (t : Sample) : ℚ :=
  (mulBounds (subBounds (slopeBounds k t) (pointBounds slope))
    ⟨lo-t.argument,hi-t.argument⟩).lo

def checkPiece (r : Region) (k slope intercept lo hi : ℚ) (p : Piece) : Bool :=
  if hi < lo then true else
    decide (r.lo ≤ lo ∧ lo ≤ hi ∧ hi ≤ r.hi) &&
    if convexSign r k then
      p.tangent.check && decide (lo ≤ p.tangent.argument ∧ p.tangent.argument ≤ hi ∧
        intercept ≤ (valueBounds k p.tangent).lo - slope*p.tangent.argument +
          tangentPayment k slope lo hi p.tangent)
    else
      (p.left.check && p.right.check) &&
      decide (p.left.argument = lo ∧ p.right.argument = hi ∧
        slope*lo+intercept ≤ (valueBounds k p.left).lo ∧
        slope*hi+intercept ≤ (valueBounds k p.right).lo)

theorem checkPiece_sound (r : Region) (k slope intercept lo hi : ℚ) (p : Piece)
    (h : checkPiece r k slope intercept lo hi p = true)
    {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    (slope : ℝ)*x+intercept ≤ energy k x := by
  have hord : lo ≤ hi := by exact_mod_cast hx.1.trans hx.2
  have hnot : ¬ hi < lo := not_lt.mpr hord
  simp only [checkPiece, hnot, ite_false, Bool.and_eq_true_iff] at h
  obtain ⟨hshape,hcase⟩ := h
  obtain ⟨hl,_,hh⟩ := of_decide_eq_true hshape
  have hlR : (r.lo : ℝ) ≤ lo := by exact_mod_cast hl
  have hhR : (hi : ℝ) ≤ r.hi := by exact_mod_cast hh
  have hxR : x ∈ Icc (r.lo : ℝ) r.hi := ⟨hlR.trans hx.1,hx.2.trans hhR⟩
  cases hc : convexSign r k with
  | true =>
      simp only [hc, ite_true, Bool.and_eq_true_iff] at hcase
      obtain ⟨ht,hfin⟩ := hcase
      obtain ⟨hal,hah,hbound⟩ := of_decide_eq_true hfin
      have ha : (lo : ℝ) ≤ p.tangent.argument ∧ (p.tangent.argument : ℝ) ≤ hi :=
        ⟨by exact_mod_cast hal,by exact_mod_cast hah⟩
      have hsign : if r = .middle then (k : ℝ) ≤ 0 else 0 ≤ (k : ℝ) := by
        unfold convexSign at hc
        split_ifs at hc ⊢ <;> exact_mod_cast of_decide_eq_true hc
      have htan := convex_tangent (convex_region r (k : ℝ) hsign)
        ⟨hlR.trans ha.1,ha.2.trans hhR⟩ hxR (energy_hasDeriv k p.tangent.argument)
      have hv := (valueBounds_sound k p.tangent ht).1
      have hsl := slopeBounds_sound k p.tangent ht
      have hdx : Contains ⟨lo-p.tangent.argument,hi-p.tangent.argument⟩
          (x-p.tangent.argument) := by
        constructor <;> push_cast <;> linarith [hx.1,hx.2]
      have hpay := (mulBounds_contains
        (subBounds_contains hsl (pointBounds_contains slope)) hdx).1
      change (tangentPayment k slope lo hi p.tangent : ℝ) ≤
        (derivative k p.tangent.argument-(slope : ℝ))*(x-p.tangent.argument) at hpay
      have hb : (intercept : ℝ) ≤ (valueBounds k p.tangent).lo -
          (slope : ℝ)*p.tangent.argument + tangentPayment k slope lo hi p.tangent := by
        exact_mod_cast hbound
      nlinarith
  | false =>
      simp only [hc, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff] at hcase
      obtain ⟨⟨hlcheck,hhcheck⟩,hfin⟩ := hcase
      obtain ⟨hla,hha,hll,hhh⟩ := of_decide_eq_true hfin
      have hsign : if r = .middle then 0 ≤ (k : ℝ) else (k : ℝ) ≤ 0 := by
        unfold convexSign at hc
        split_ifs at hc ⊢
        · have hn : ¬ k ≤ 0 := of_decide_eq_false hc
          exact_mod_cast le_of_lt (lt_of_not_ge hn)
        · have hn : ¬ 0 ≤ k := of_decide_eq_false hc
          exact_mod_cast le_of_lt (lt_of_not_ge hn)
      have hleft := (valueBounds_sound k p.left hlcheck).1
      have hright := (valueBounds_sound k p.right hhcheck).1
      rw [hla] at hleft
      rw [hha] at hright
      have hlb : (slope : ℝ)*(lo : ℝ)+intercept ≤ (valueBounds k p.left).lo := by
        exact_mod_cast hll
      have hhb : (slope : ℝ)*(hi : ℝ)+intercept ≤ (valueBounds k p.right).lo := by
        exact_mod_cast hhh
      exact affine_below_concave (concave_region r (k : ℝ) hsign)
        ⟨hlR,by exact_mod_cast hord.trans hh⟩
        ⟨by exact_mod_cast hl.trans hord,hhR⟩ hx (hlb.trans hleft) (hhb.trans hright)

structure Certificate where
  first : Piece
  middle : Piece
  last : Piece
  deriving DecidableEq, Repr

def check (k slope intercept lo hi : ℚ) (c : Certificate) : Bool :=
  ((decide (0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1) &&
  checkPiece .first k slope intercept lo (min hi (1/4)) c.first) &&
  checkPiece .middle k slope intercept (max lo (1/4)) (min hi (3/4)) c.middle) &&
  checkPiece .last k slope intercept (max lo (3/4)) hi c.last

theorem sound (k slope intercept lo hi : ℚ) (c : Certificate)
    (h : check k slope intercept lo hi c = true)
    {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    (slope : ℝ)*x+intercept ≤ energy k x := by
  simp only [check,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨_hshape,hfirst⟩,hmiddle⟩,hlast⟩ := h
  by_cases hquarter : x ≤ 1/4
  · apply checkPiece_sound .first k slope intercept lo (min hi (1/4)) c.first hfirst
    refine ⟨hx.1,?_⟩
    simpa using (show x ≤ min (hi : ℝ) (1/4) from le_min hx.2 hquarter)
  · by_cases hthree : x ≤ 3/4
    · apply checkPiece_sound .middle k slope intercept
        (max lo (1/4)) (min hi (3/4)) c.middle hmiddle
      constructor
      · simpa using (show max (lo : ℝ) (1/4) ≤ x from max_le hx.1 (le_of_not_ge hquarter))
      · simpa using (show x ≤ min (hi : ℝ) (3/4) from le_min hx.2 hthree)
    · apply checkPiece_sound .last k slope intercept (max lo (3/4)) hi c.last hlast
      refine ⟨?_,hx.2⟩
      simpa using (show max (lo : ℝ) (3/4) ≤ x from max_le hx.1 (le_of_not_ge hthree))

end DiskCovering.Energy.Graph.RoundedSchurAngles
