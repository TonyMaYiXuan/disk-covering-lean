module

public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
# Whole-interval affine cosine certificates

A certificate is a closed chain of monotone pieces and small midpoint boxes.
Sine is monotone on each of the three quarter-cut bands.  This proves a sign
for the derivative on the *entire* monotone piece.  Critical brackets need no
root oracle: a global Lipschitz bound encloses every point of the bracket.
The same theorem applies to all source envelopes and to independent competitor
phases.  In particular no candidate symmetry is used.
-/

namespace DiskCovering.N17.Lower.Residual.CosineEnvelope

open Set Exact.Interval

noncomputable def value (p x : ℝ) : ℝ := Real.cos (2 * Real.pi * x) - p * x
noncomputable def slope (p x : ℝ) : ℝ := -2 * Real.pi * Real.sin (2 * Real.pi * x) - p

theorem hasDeriv_value (p x : ℝ) : HasDerivAt (value p) (slope p x) x := by
  have ha := (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hc := (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x ha
  have hp := (hasDerivAt_id x).const_mul p
  convert hc.sub hp using 1 <;> try rfl
  simp only [slope, mul_one]
  ring

theorem continuous_value (p : ℝ) : Continuous (value p) :=
  (show Differentiable ℝ (value p) from fun x => (hasDeriv_value p x).differentiableAt).continuous

/-- The extra `8` is a rational upper bound for `2π`. -/
theorem value_lipschitz (p x y : ℝ) :
    |value p x - value p y| ≤ (8 + |p|) * |x - y| := by
  have hc := Real.abs_cos_sub_cos_le (2 * Real.pi * x) (2 * Real.pi * y)
  have hp : |p * (x-y)| = |p| * |x-y| := abs_mul _ _
  have he : |2 * Real.pi * x - 2 * Real.pi * y| =
      2 * Real.pi * |x-y| := by
    rw [show 2 * Real.pi * x - 2 * Real.pi * y =
      (2 * Real.pi) * (x-y) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hpi : 2 * Real.pi * |x-y| ≤ 8 * |x-y| :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)
  calc
    _ = |(Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) -
        p * (x-y)| := by congr 1; unfold value; ring
    _ ≤ |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| +
        |p * (x-y)| := abs_sub _ _
    _ ≤ (8 + |p|) * |x-y| := by rw [hp]; rw [he] at hc; nlinarith

def sinPoint (u : ℚ) : Bounds :=
  if u = 0 ∨ u = 1 / 2 ∨ u = 1 then ⟨0, 0⟩
  else if u = 1 / 4 then ⟨1, 1⟩
  else if u = 3 / 4 then ⟨-1, -1⟩
  else ⟨(Exact.Interval.RationalTrig.sinTurnBounds u).1, (Exact.Interval.RationalTrig.sinTurnBounds u).2⟩

def cosPoint (u : ℚ) : Bounds :=
  if u = 0 ∨ u = 1 then ⟨1, 1⟩
  else if u = 1 / 2 then ⟨-1, -1⟩
  else if u = 1 / 4 ∨ u = 3 / 4 then ⟨0, 0⟩
  else ⟨(Exact.Interval.RationalTrig.cosTurnBounds u).1, (Exact.Interval.RationalTrig.cosTurnBounds u).2⟩

private theorem sin_quarter : Real.sin (2 * Real.pi * (1/4 : ℝ)) = 1 := by
  rw [show 2 * Real.pi * (1/4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

private theorem sin_three_quarters : Real.sin (2 * Real.pi * (3/4 : ℝ)) = -1 := by
  rw [show 2 * Real.pi * (3/4 : ℝ) = Real.pi + Real.pi/2 by ring,
    Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

private theorem cos_quarter : Real.cos (2 * Real.pi * (1/4 : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (1/4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]

private theorem cos_three_quarters : Real.cos (2 * Real.pi * (3/4 : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (3/4 : ℝ) = Real.pi + Real.pi/2 by ring,
    Real.cos_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

theorem sinPoint_sound (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    Contains (sinPoint u) (Real.sin (2 * Real.pi * u)) := by
  unfold sinPoint
  split_ifs with h hq ht
  · rcases h with h | h | h
    · subst u; simp [Contains]
    · subst u
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
      norm_num [Contains]
    · subst u; simp [Contains, Real.sin_two_pi]
  · subst u; norm_num [Contains, sin_quarter]
  · subst u; norm_num [Contains, sin_three_quarters]
  · exact Exact.Interval.RationalTrig.sinTurn_enclosed u hu

theorem cosPoint_sound (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    Contains (cosPoint u) (Real.cos (2 * Real.pi * u)) := by
  unfold cosPoint
  split_ifs with h hh hq
  · rcases h with h | h
    · subst u; simp [Contains]
    · subst u; simp [Contains, Real.cos_two_pi]
  · subst u
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num [Contains]
  · rcases hq with hq | hq
    · subst u; norm_num [Contains, cos_quarter]
    · subst u; norm_num [Contains, cos_three_quarters]
  · exact Exact.Interval.RationalTrig.cosTurn_enclosed u hu

def mulHull (a b : Bounds) : Bounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

theorem mulHull_sound {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (mulHull a b) (x*y) := by
  apply Exact.Interval.mul (a := a) (b := b) (c := mulHull a b) _ hx hy
  simp [CheckMul, mulHull, min_le_iff, le_max_iff]

inductive Band where
  | first | middle | last
  deriving DecidableEq, Repr

def Band.Valid : Band → ℚ → ℚ → Prop
  | .first, lo, hi => 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1/4
  | .middle, lo, hi => 1/4 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 3/4
  | .last, lo, hi => 3/4 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1

instance (band : Band) (lo hi : ℚ) : Decidable (band.Valid lo hi) := by
  cases band <;> unfold Band.Valid <;> infer_instance

def sinRange (band : Band) (lo hi : ℚ) : Bounds :=
  match band with
  | .middle => ⟨(sinPoint hi).lo, (sinPoint lo).hi⟩
  | _ => ⟨(sinPoint lo).lo, (sinPoint hi).hi⟩

private theorem sin_turn_mono_first {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1/4) (hab : a ≤ b) :
    Real.sin (2*Real.pi*a) ≤ Real.sin (2*Real.pi*b) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])

private theorem sin_turn_anti_middle {a b : ℝ}
    (ha : 1/4 ≤ a) (hb : b ≤ 3/4) (hab : a ≤ b) :
    Real.sin (2*Real.pi*b) ≤ Real.sin (2*Real.pi*a) := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := Real.pi - 2*Real.pi*b) (y := Real.pi - 2*Real.pi*a)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  simpa only [Real.sin_pi_sub] using h

private theorem sin_turn_mono_last {a b : ℝ}
    (ha : 3/4 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Real.sin (2*Real.pi*a) ≤ Real.sin (2*Real.pi*b) := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := 2*Real.pi*a - 2*Real.pi) (y := 2*Real.pi*b - 2*Real.pi)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  simpa only [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi,
    mul_one, mul_zero, sub_zero] using h

theorem sinRange_sound (band : Band) (lo hi : ℚ)
    (hv : band.Valid lo hi) {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    Contains (sinRange band lo hi) (Real.sin (2*Real.pi*x)) := by
  have hl01 : 0 ≤ lo ∧ lo ≤ 1 := by cases band <;> dsimp [Band.Valid] at hv <;> constructor <;> linarith
  have hh01 : 0 ≤ hi ∧ hi ≤ 1 := by cases band <;> dsimp [Band.Valid] at hv <;> constructor <;> linarith
  have hl := sinPoint_sound lo hl01
  have hh := sinPoint_sound hi hh01
  cases band with
  | first =>
    obtain ⟨ha, hab, hb⟩ := hv
    have haR : (0 : ℝ) ≤ lo := by exact_mod_cast ha
    have hbR : (hi : ℝ) ≤ 1/4 := by
      have h := (Rat.cast_le.mpr hb : (hi : ℝ) ≤ ((1/4 : ℚ) : ℝ))
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
      exact h
    exact ⟨hl.1.trans (sin_turn_mono_first haR (hx.2.trans hbR) hx.1),
      (sin_turn_mono_first (haR.trans hx.1) hbR hx.2).trans hh.2⟩
  | middle =>
    obtain ⟨ha, hab, hb⟩ := hv
    have haR : (1/4 : ℝ) ≤ lo := by
      have h := (Rat.cast_le.mpr ha : ((1/4 : ℚ) : ℝ) ≤ (lo : ℝ))
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
      exact h
    have hbR : (hi : ℝ) ≤ 3/4 := by
      have h := (Rat.cast_le.mpr hb : (hi : ℝ) ≤ ((3/4 : ℚ) : ℝ))
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
      exact h
    exact ⟨hh.1.trans (sin_turn_anti_middle (haR.trans hx.1) hbR hx.2),
      (sin_turn_anti_middle haR (hx.2.trans hbR) hx.1).trans hl.2⟩
  | last =>
    obtain ⟨ha, hab, hb⟩ := hv
    have haR : (3/4 : ℝ) ≤ lo := by
      have h := (Rat.cast_le.mpr ha : ((3/4 : ℚ) : ℝ) ≤ (lo : ℝ))
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
      exact h
    have hbR : (hi : ℝ) ≤ 1 := by exact_mod_cast hb
    exact ⟨hl.1.trans (sin_turn_mono_last haR (hx.2.trans hbR) hx.1),
      (sin_turn_mono_last (haR.trans hx.1) hbR hx.2).trans hh.2⟩

def negativeTwoPi : Bounds :=
  ⟨-2 * Exact.Interval.ScalarTrigInterval.piBounds.hi, -2 * Exact.Interval.ScalarTrigInterval.piBounds.lo⟩

theorem negativeTwoPi_sound : Contains negativeTwoPi (-2 * Real.pi) := by
  have h := Exact.Interval.ScalarTrigInterval.pi_contains
  constructor <;> dsimp [Contains, negativeTwoPi] at * <;> push_cast <;> linarith [h.1, h.2]

def derivativeRange (band : Band) (lo hi p : ℚ) : Bounds :=
  let a := mulHull negativeTwoPi (sinRange band lo hi)
  ⟨a.lo-p, a.hi-p⟩

theorem derivativeRange_sound (band : Band) (lo hi p : ℚ)
    (hv : band.Valid lo hi) {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    Contains (derivativeRange band lo hi p) (slope p x) := by
  have h := mulHull_sound negativeTwoPi_sound (sinRange_sound band lo hi hv hx)
  dsimp [derivativeRange, slope, Contains] at *
  push_cast
  constructor <;> linarith [h.1, h.2]

def pointRange (u p : ℚ) : Bounds :=
  ⟨(cosPoint u).lo-p*u, (cosPoint u).hi-p*u⟩

theorem pointRange_sound (u p : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    Contains (pointRange u p) (value p u) := by
  have h := cosPoint_sound u hu
  dsimp [pointRange, value, Contains] at *
  push_cast
  constructor <;> linarith [h.1, h.2]

def boxRange (lo hi p : ℚ) : Bounds :=
  let mid := (lo+hi)/2
  let err := (8+|p|) * ((hi-lo)/2)
  let v := pointRange mid p
  ⟨v.lo-err, v.hi+err⟩

theorem boxRange_sound (lo hi p : ℚ)
    (hlo : 0 ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ 1)
    {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    Contains (boxRange lo hi p) (value p x) := by
  let mid : ℚ := (lo+hi)/2
  have hm : 0 ≤ mid ∧ mid ≤ 1 := by dsimp [mid]; constructor <;> linarith
  have hmval := pointRange_sound mid p hm
  have hdist : |x-(mid : ℝ)| ≤ ((hi-lo)/2 : ℚ) := by
    rw [_root_.abs_le]
    dsimp [mid]
    push_cast
    constructor <;> linarith [hx.1, hx.2]
  have herr := (value_lipschitz (p : ℝ) x mid).trans
    (mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 8+|(p : ℝ)|))
  obtain ⟨herrlo, herrhi⟩ := abs_le.mp herr
  dsimp [Contains] at hmval
  push_cast at herrlo herrhi
  dsimp [boxRange, Contains]
  push_cast
  change (pointRange mid p).lo - (8+|(p : ℝ)|) * (((hi : ℝ)-lo)/2) ≤ value p x ∧
    value p x ≤ (pointRange mid p).hi + (8+|(p : ℝ)|) * (((hi : ℝ)-lo)/2)
  constructor <;> linarith [hmval.1, hmval.2]

inductive Mode where
  | increasing | decreasing | box
  deriving DecidableEq, Repr

structure Segment where
  lo : ℚ
  hi : ℚ
  band : Band
  mode : Mode
  deriving DecidableEq, Repr

def Segment.Valid (s : Segment) (p lower upper : ℚ) : Prop :=
  0 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi ≤ 1 ∧
  match s.mode with
  | .increasing => s.band.Valid s.lo s.hi ∧
      0 ≤ (derivativeRange s.band s.lo s.hi p).lo ∧
      lower ≤ (pointRange s.lo p).lo ∧ (pointRange s.hi p).hi ≤ upper
  | .decreasing => s.band.Valid s.lo s.hi ∧
      (derivativeRange s.band s.lo s.hi p).hi ≤ 0 ∧
      lower ≤ (pointRange s.hi p).lo ∧ (pointRange s.lo p).hi ≤ upper
  | .box => lower ≤ (boxRange s.lo s.hi p).lo ∧
      (boxRange s.lo s.hi p).hi ≤ upper

instance (s : Segment) (p lower upper : ℚ) : Decidable (s.Valid p lower upper) := by
  unfold Segment.Valid
  cases s.mode <;> infer_instance

def Segment.check (s : Segment) (p lower upper : ℚ) : Bool :=
  decide (s.Valid p lower upper)

theorem Segment.sound (s : Segment) (p lower upper : ℚ)
    (hc : s.check p lower upper = true) {x : ℝ}
    (hx : (s.lo : ℝ) ≤ x ∧ x ≤ (s.hi : ℝ)) :
    (lower : ℝ) ≤ value p x ∧ value p x ≤ (upper : ℝ) := by
  have hv : s.Valid p lower upper := of_decide_eq_true hc
  obtain ⟨hlo, horder, hhi, hm⟩ := hv
  have hleft := pointRange_sound s.lo p ⟨hlo, horder.trans hhi⟩
  have hright := pointRange_sound s.hi p ⟨hlo.trans horder, hhi⟩
  have hord : (s.lo : ℝ) ≤ s.hi := by exact_mod_cast horder
  cases hmode : s.mode with
  | increasing =>
    simp only [hmode] at hm
    obtain ⟨hband, hsign, hl, hu⟩ := hm
    have hmono : MonotoneOn (value (p : ℝ)) (Icc (s.lo : ℝ) s.hi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_value _).continuousOn
        (fun y _ => (hasDeriv_value (p : ℝ) y).differentiableAt.differentiableWithinAt)
      intro y hy
      rw [(hasDeriv_value (p : ℝ) y).deriv]
      have hy' : y ∈ Icc (s.lo : ℝ) s.hi := interior_subset hy
      have hd := derivativeRange_sound s.band s.lo s.hi p hband hy'
      have hs : (0 : ℝ) ≤ (derivativeRange s.band s.lo s.hi p).lo := by exact_mod_cast hsign
      exact hs.trans hd.1
    have hloR : (lower : ℝ) ≤ (pointRange s.lo p).lo := by exact_mod_cast hl
    have hhiR : ((pointRange s.hi p).hi : ℝ) ≤ upper := by exact_mod_cast hu
    exact ⟨hloR.trans (hleft.1.trans (hmono ⟨le_rfl, hord⟩ hx hx.1)),
      (hmono hx ⟨hord, le_rfl⟩ hx.2).trans (hright.2.trans hhiR)⟩
  | decreasing =>
    simp only [hmode] at hm
    obtain ⟨hband, hsign, hl, hu⟩ := hm
    have hmono : AntitoneOn (value (p : ℝ)) (Icc (s.lo : ℝ) s.hi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (continuous_value _).continuousOn
        (fun y _ => (hasDeriv_value (p : ℝ) y).differentiableAt.differentiableWithinAt)
      intro y hy
      rw [(hasDeriv_value (p : ℝ) y).deriv]
      have hy' : y ∈ Icc (s.lo : ℝ) s.hi := interior_subset hy
      have hd := derivativeRange_sound s.band s.lo s.hi p hband hy'
      have hs : ((derivativeRange s.band s.lo s.hi p).hi : ℝ) ≤ 0 := by exact_mod_cast hsign
      exact hd.2.trans hs
    have hloR : (lower : ℝ) ≤ (pointRange s.hi p).lo := by exact_mod_cast hl
    have hhiR : ((pointRange s.lo p).hi : ℝ) ≤ upper := by exact_mod_cast hu
    exact ⟨hloR.trans (hright.1.trans (hmono hx ⟨hord, le_rfl⟩ hx.2)),
      (hmono ⟨le_rfl, hord⟩ hx hx.1).trans (hleft.2.trans hhiR)⟩
  | box =>
    simp only [hmode] at hm
    have hb := boxRange_sound s.lo s.hi p hlo horder hhi hx
    have hl : (lower : ℝ) ≤ (boxRange s.lo s.hi p).lo := by exact_mod_cast hm.1
    have hu : ((boxRange s.lo s.hi p).hi : ℝ) ≤ upper := by exact_mod_cast hm.2
    exact ⟨hl.trans hb.1, hb.2.trans hu⟩

def chainCheck (lo hi p lower upper : ℚ) : List Segment → Bool
  | [] => false
  | [s] => decide (s.lo = lo ∧ s.hi = hi) && s.check p lower upper
  | s :: t :: rest => decide (s.lo = lo) && s.check p lower upper &&
      chainCheck s.hi hi p lower upper (t :: rest)

theorem chainCheck_sound (lo hi p lower upper : ℚ) (segments : List Segment)
    (hc : chainCheck lo hi p lower upper segments = true)
    {x : ℝ} (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    (lower : ℝ) ≤ value p x ∧ value p x ≤ (upper : ℝ) := by
  induction segments generalizing lo with
  | nil => simp [chainCheck] at hc
  | cons s rest ih =>
    cases rest with
    | nil =>
      have h : (s.lo = lo ∧ s.hi = hi) ∧ s.check p lower upper = true := by
        simpa only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
      apply s.sound p lower upper h.2
      simpa only [h.1.1, h.1.2] using hx
    | cons t tail =>
      have h : (s.lo = lo ∧ s.check p lower upper = true) ∧
          chainCheck s.hi hi p lower upper (t :: tail) = true := by
        simpa only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
      by_cases hs : x ≤ (s.hi : ℝ)
      · exact s.sound p lower upper h.1.2 ⟨by simpa only [h.1.1] using hx.1, hs⟩
      · exact ih s.hi h.2 ⟨le_of_not_ge hs, hx.2⟩

structure Certificate where
  sourceId : String
  lo : ℚ
  hi : ℚ
  p : ℚ
  lower : ℚ
  upper : ℚ
  segments : List Segment

def Certificate.check (c : Certificate) : Bool :=
  decide (0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 1) &&
    chainCheck c.lo c.hi c.p c.lower c.upper c.segments

theorem Certificate.sound (c : Certificate) (hc : c.check = true)
    {x : ℝ} (hx : (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ)) :
    (c.lower : ℝ) ≤ Real.cos (2*Real.pi*x) - (c.p : ℝ)*x ∧
    Real.cos (2*Real.pi*x) - (c.p : ℝ)*x ≤ (c.upper : ℝ) :=
  by
    simp only [Certificate.check, Bool.and_eq_true] at hc
    exact chainCheck_sound c.lo c.hi c.p c.lower c.upper c.segments hc.2 hx

/-- Reflection transports a universal interval bound to a second realization.
It does not assert any reflection equality among the phases of one realization.
-/
theorem reflected_sound (c : Certificate) (hc : c.check = true)
    {x : ℝ} (hx : (1-c.hi : ℚ) ≤ x ∧ x ≤ (1-c.lo : ℚ)) :
    (c.lower+c.p : ℚ) ≤ Real.cos (2*Real.pi*x) + (c.p : ℝ)*x ∧
    Real.cos (2*Real.pi*x) + (c.p : ℝ)*x ≤ (c.upper+c.p : ℚ) := by
  have harg : (c.lo : ℝ) ≤ 1-x ∧ 1-x ≤ (c.hi : ℝ) := by
    push_cast at hx
    constructor <;> linarith [hx.1, hx.2]
  have h := c.sound hc harg
  have he : Real.cos (2*Real.pi*(1-x)) = Real.cos (2*Real.pi*x) := by
    rw [show 2*Real.pi*(1-x) = 2*Real.pi - 2*Real.pi*x by ring,
      Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  rw [he] at h
  push_cast
  constructor <;> linarith [h.1, h.2]

/-- A named original envelope can reuse a canonical proof by reflection while
retaining its exact original interval, slope and (possibly weaker) output bounds.
-/
structure Alias (n : ℕ) where
  family : String
  sourceId : String
  canonical : Fin n
  reflected : Bool
  lo : ℚ
  hi : ℚ
  p : ℚ
  lower : ℚ
  upper : ℚ

def Alias.check {n : ℕ} (a : Alias n) (table : Fin n → Certificate) : Bool :=
  let c := table a.canonical
  if a.reflected then
    decide (a.lo = 1-c.hi ∧ a.hi = 1-c.lo ∧ a.p = -c.p ∧
      a.lower ≤ c.lower+c.p ∧ c.upper+c.p ≤ a.upper)
  else
    decide (a.lo = c.lo ∧ a.hi = c.hi ∧ a.p = c.p ∧
      a.lower ≤ c.lower ∧ c.upper ≤ a.upper)

theorem Alias.sound {n : ℕ} (a : Alias n) (table : Fin n → Certificate)
    (hc : (table a.canonical).check = true) (ha : a.check table = true)
    {x : ℝ} (hx : (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)) :
    (a.lower : ℝ) ≤ Real.cos (2*Real.pi*x) - (a.p : ℝ)*x ∧
      Real.cos (2*Real.pi*x) - (a.p : ℝ)*x ≤ (a.upper : ℝ) := by
  let c := table a.canonical
  by_cases hr : a.reflected = true
  · have h : a.lo = 1-c.hi ∧ a.hi = 1-c.lo ∧ a.p = -c.p ∧
        a.lower ≤ c.lower+c.p ∧ c.upper+c.p ≤ a.upper := by
      apply of_decide_eq_true
      simpa [Alias.check, hr, c] using ha
    have hx' : (1-c.hi : ℚ) ≤ x ∧ x ≤ (1-c.lo : ℚ) := by
      simpa only [h.1, h.2.1] using hx
    have hs := reflected_sound c hc hx'
    have hl : (a.lower : ℝ) ≤ (c.lower+c.p : ℚ) := by exact_mod_cast h.2.2.2.1
    have hu : (c.upper+c.p : ℚ) ≤ (a.upper : ℝ) := by exact_mod_cast h.2.2.2.2
    have hp : (a.p : ℝ) = -(c.p : ℝ) := by exact_mod_cast h.2.2.1
    rw [hp]
    constructor <;> linarith [hs.1, hs.2]
  · have hr' : a.reflected = false := by
      cases h : a.reflected <;> simp_all
    have h : a.lo = c.lo ∧ a.hi = c.hi ∧ a.p = c.p ∧
        a.lower ≤ c.lower ∧ c.upper ≤ a.upper := by
      apply of_decide_eq_true
      simpa [Alias.check, hr', c] using ha
    have hx' : (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ) := by
      simpa only [h.1, h.2.1] using hx
    have hs := c.sound hc hx'
    have hl : (a.lower : ℝ) ≤ c.lower := by exact_mod_cast h.2.2.2.1
    have hu : (c.upper : ℝ) ≤ a.upper := by exact_mod_cast h.2.2.2.2
    rw [h.2.2.1]
    exact ⟨hl.trans hs.1, hs.2.trans hu⟩

end DiskCovering.N17.Lower.Residual.CosineEnvelope
