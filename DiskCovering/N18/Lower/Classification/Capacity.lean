module

public import DiskCovering.N18.Root.ThresholdBounds
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Energy.Analytic.ConcaveSecantSupport

@[expose] public section

/-! Exact evaluation certificates for the actual F/J capacity functions.
The independent global concavity and physical-shadow inequalities are not
assumed by the evaluator and are not consequences of its finite checks. -/

namespace DiskCovering.N18.Lower.Classification.Capacity
open Root (arcCapA thresholdU)

open Exact.Interval

inductive Kind where
  | F
  | J
  deriving DecidableEq, Repr

noncomputable def scaledRadius (a : ℝ) : ℝ :=
  (Real.cos (Real.pi * a) -
    Real.sqrt ((thresholdU : ℝ) ^ 2 - Real.sin (Real.pi * a) ^ 2)) /
      (thresholdU : ℝ)

noncomputable def value : Kind → ℝ → ℝ
  | .F, a => Real.arcsin ((scaledRadius a - 1)⁻¹) / Real.pi
  | .J, a => (Real.arcsin ((scaledRadius a - 1)⁻¹) / Real.pi +
      1 / 2 - Real.arcsin ((scaledRadius a - 1) / 2) / Real.pi) / 2

/-- This records the exact physical branch, including J's incident-origin
restriction. Concavity on this set is an independent continuous theorem. -/
def domain (kind : Kind) : Set ℝ := {a |
  0 ≤ a ∧ a ≤ (arcCapA : ℝ) ∧
  Real.sin (Real.pi * a) ≤ (thresholdU : ℝ) ∧
  2 < scaledRadius a ∧ (kind = .J → scaledRadius a ≤ 3)}

def CheckAsinPi (a b : Bounds) : Prop :=
  -1 ≤ a.lo ∧ a.hi ≤ 1 ∧ 0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ 1 / 2 ∧
  (Exact.Interval.RationalTrig.sinTurnBounds (b.lo / 2)).2 ≤ a.lo ∧
  a.hi ≤ (Exact.Interval.RationalTrig.sinTurnBounds (b.hi / 2)).1

instance (a b : Bounds) : Decidable (CheckAsinPi a b) := by
  unfold CheckAsinPi
  infer_instance

theorem asinPi_sound {a b : Bounds} (h : CheckAsinPi a b)
    {x : ℝ} (hx : Contains a x) : Contains b (Real.arcsin x / Real.pi) := by
  obtain ⟨ha0, ha1, hb0, hbord, hb1, hsl, hsh⟩ := h
  have hloDom : 0 ≤ b.lo / 2 ∧ b.lo / 2 ≤ 1 := by constructor <;> linarith
  have hhiDom : 0 ≤ b.hi / 2 ∧ b.hi / 2 ≤ 1 := by constructor <;> linarith
  have hlo := (Exact.Interval.RationalTrig.sinTurn_enclosed (b.lo / 2) hloDom).2
  have hhi := (Exact.Interval.RationalTrig.sinTurn_enclosed (b.hi / 2) hhiDom).1
  have hloEq : 2 * Real.pi * ((b.lo / 2 : ℚ) : ℝ) = Real.pi * (b.lo : ℝ) := by
    push_cast
    ring
  have hhiEq : 2 * Real.pi * ((b.hi / 2 : ℚ) : ℝ) = Real.pi * (b.hi : ℝ) := by
    push_cast
    ring
  rw [hloEq] at hlo
  rw [hhiEq] at hhi
  have ha0R : (-1 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
  have ha1R : (a.hi : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hb0R : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
  have hbordR : (b.lo : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast hbord
  have hb1R : (b.hi : ℝ) ≤ 1 / 2 := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hb1
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hslR : ((Exact.Interval.RationalTrig.sinTurnBounds (b.lo / 2)).2 : ℝ) ≤ (a.lo : ℝ) := by
    exact_mod_cast hsl
  have hshR : (a.hi : ℝ) ≤ ((Exact.Interval.RationalTrig.sinTurnBounds (b.hi / 2)).1 : ℝ) := by
    exact_mod_cast hsh
  have hxDom : x ∈ Set.Icc (-1) 1 := ⟨ha0R.trans hx.1, hx.2.trans ha1R⟩
  have haLo : Real.pi * (b.lo : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have haHi : Real.pi * (b.hi : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have hleft := (Real.le_arcsin_iff_sin_le haLo hxDom).2
    (hlo.trans (hslR.trans hx.1))
  have hright := (Real.arcsin_le_iff_le_sin hxDom haHi).2
    (hx.2.trans (hshR.trans hhi))
  constructor
  · apply (le_div_iff₀ Real.pi_pos).2
    simpa only [mul_comm] using hleft
  · apply (div_le_iff₀ Real.pi_pos).2
    simpa only [mul_comm] using hright

structure Sample where
  kind : Kind
  arc : ℚ
  sine : Bounds
  cosine : Bounds
  root : Bounds
  inverse : Bounds
  asinInverse : Bounds
  asinHalf : Bounds
  deriving Repr

def Sample.rootArgument (s : Sample) : Bounds :=
  subBounds (pointBounds (thresholdU ^ 2)) (mulBounds s.sine s.sine)

def Sample.scaled (s : Sample) : Bounds :=
  scaleBounds (subBounds s.cosine s.root) thresholdU⁻¹

def Sample.offset (s : Sample) : Bounds := subBounds s.scaled (pointBounds 1)

def Sample.halfOffset (s : Sample) : Bounds := scaleBounds s.offset (1 / 2)

def Sample.result (s : Sample) : Bounds :=
  match s.kind with
  | .F => s.asinInverse
  | .J => scaleBounds
      (subBounds (addBounds s.asinInverse (pointBounds (1 / 2))) s.asinHalf) (1 / 2)

def Sample.Valid (s : Sample) : Prop :=
  Exact.Interval.RationalTrig.checkSinTurn (s.arc / 2) s.sine.lo s.sine.hi = true ∧
  Exact.Interval.RationalTrig.checkCosTurn (s.arc / 2) s.cosine.lo s.cosine.hi = true ∧
  CheckSqrt s.rootArgument s.root ∧
  CheckInv s.offset s.inverse ∧
  CheckAsinPi s.inverse s.asinInverse ∧
  (s.kind = .J → CheckAsinPi s.halfOffset s.asinHalf) ∧
  0 ≤ s.arc ∧ s.arc ≤ arcCapA ∧ s.sine.hi ≤ thresholdU ∧
  2 < s.scaled.lo ∧ (s.kind = .J → s.scaled.hi ≤ 3)

instance (s : Sample) : Decidable s.Valid := by
  unfold Sample.Valid
  infer_instance

def Sample.check (s : Sample) : Bool := decide s.Valid

theorem Sample.sound (s : Sample) (h : s.check = true) :
    Contains s.result (value s.kind (s.arc : ℝ)) := by
  have hv : s.Valid := of_decide_eq_true h
  obtain ⟨hs, hc, hr, hinv, hasin, hhalf, _hrest⟩ := hv
  have hsin := Exact.Interval.RationalTrig.sinTurnBounds_sound (s.arc / 2) s.sine.lo s.sine.hi hs
  have hcos := Exact.Interval.RationalTrig.cosTurnBounds_sound (s.arc / 2) s.cosine.lo s.cosine.hi hc
  have heq : 2 * Real.pi * ((s.arc / 2 : ℚ) : ℝ) = Real.pi * (s.arc : ℝ) := by
    push_cast
    ring
  rw [heq] at hsin hcos
  have hsq : Contains (mulBounds s.sine s.sine) (Real.sin (Real.pi * (s.arc : ℝ)) ^ 2) := by
    simpa only [pow_two] using mulBounds_contains hsin hsin
  have hU2 : Contains (pointBounds (thresholdU ^ 2)) ((thresholdU : ℝ) ^ 2) := by
    convert pointBounds_contains (thresholdU ^ 2) using 1
    norm_num
  have harg : Contains s.rootArgument
      ((thresholdU : ℝ) ^ 2 - Real.sin (Real.pi * (s.arc : ℝ)) ^ 2) :=
    subBounds_contains hU2 hsq
  have hsqrt := Exact.Interval.sqrt hr harg
  have hscaled : Contains s.scaled (scaledRadius (s.arc : ℝ)) := by
    simpa only [Sample.scaled, scaledRadius, div_eq_mul_inv, Rat.cast_inv] using
      scaleBounds_contains (subBounds_contains hcos hsqrt) thresholdU⁻¹
  have hoff : Contains s.offset (scaledRadius (s.arc : ℝ) - 1) := by
    simpa only [Sample.offset, Rat.cast_one] using
      subBounds_contains hscaled (pointBounds_contains 1)
  have hxinv := Exact.Interval.inv hinv hoff
  have hf := asinPi_sound hasin hxinv
  cases hk : s.kind with
  | F => simpa [Sample.result, hk, value] using hf
  | J =>
    have hxhalf : Contains s.halfOffset ((scaledRadius (s.arc : ℝ) - 1) / 2) := by
      simpa only [Sample.halfOffset, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_ofNat,
        div_eq_mul_inv, one_mul] using scaleBounds_contains hoff (1 / 2)
    have hj := asinPi_sound (hhalf hk) hxhalf
    have hconst : Contains (pointBounds (1 / 2)) (1 / 2 : ℝ) := by
      convert pointBounds_contains (1 / 2 : ℚ) using 1
      norm_num
    have hcomb := scaleBounds_contains
      (subBounds_contains (addBounds_contains hf hconst) hj) (1 / 2)
    simpa [Sample.result, hk, value, div_eq_mul_inv] using hcomb

theorem Sample.in_domain (s : Sample) (h : s.check = true) :
    (s.arc : ℝ) ∈ domain s.kind := by
  have hv : s.Valid := of_decide_eq_true h
  obtain ⟨hs, hc, hr, _hinv, _hasin, _hhalf, ha0, haA, hsinU, hT2, hT3⟩ := hv
  have hsin := Exact.Interval.RationalTrig.sinTurnBounds_sound (s.arc / 2) s.sine.lo s.sine.hi hs
  have hcos := Exact.Interval.RationalTrig.cosTurnBounds_sound (s.arc / 2) s.cosine.lo s.cosine.hi hc
  have heq : 2 * Real.pi * ((s.arc / 2 : ℚ) : ℝ) = Real.pi * (s.arc : ℝ) := by
    push_cast
    ring
  rw [heq] at hsin hcos
  have hsq : Contains (mulBounds s.sine s.sine) (Real.sin (Real.pi * (s.arc : ℝ)) ^ 2) := by
    simpa only [pow_two] using mulBounds_contains hsin hsin
  have hU2 : Contains (pointBounds (thresholdU ^ 2)) ((thresholdU : ℝ) ^ 2) := by
    convert pointBounds_contains (thresholdU ^ 2) using 1
    norm_num
  have hscaled : Contains s.scaled (scaledRadius (s.arc : ℝ)) := by
    have hsqrt := Exact.Interval.sqrt hr (subBounds_contains hU2 hsq)
    simpa only [Sample.scaled, scaledRadius, div_eq_mul_inv, Rat.cast_inv] using
      scaleBounds_contains (subBounds_contains hcos hsqrt) thresholdU⁻¹
  refine ⟨by exact_mod_cast ha0, by exact_mod_cast haA, ?_, ?_, ?_⟩
  · exact hsin.2.trans (by exact_mod_cast hsinU)
  · exact lt_of_lt_of_le (by exact_mod_cast hT2) hscaled.1
  · intro hk
    exact hscaled.2.trans (by exact_mod_cast hT3 hk)

structure Line where
  kind : Kind
  point : ℚ
  step : ℚ
  price : ℚ
  intercept : ℚ
  before : Sample
  center : Sample
  after : Sample
  error : ℚ
  deriving Repr

def Line.certificate (L : Line) : Energy.Analytic.ConcaveSecantSupport.Certificate where
  domainUpper := arcCapA
  point := L.point
  step := L.step
  price := L.price
  intercept := L.intercept
  before := L.before.result
  center := L.center.result
  after := L.after.result
  error := L.error

def Line.Valid (L : Line) : Prop :=
  L.before.check = true ∧ L.center.check = true ∧ L.after.check = true ∧
  L.before.kind = L.kind ∧ L.center.kind = L.kind ∧ L.after.kind = L.kind ∧
  L.before.arc = L.point - L.step ∧ L.center.arc = L.point ∧
  L.after.arc = L.point + L.step ∧ Energy.Analytic.ConcaveSecantSupport.check L.certificate = true

instance (L : Line) : Decidable L.Valid := by
  unfold Line.Valid
  infer_instance

def Line.check (L : Line) : Bool := decide L.Valid

/-- An actual line certificate supplies all three exact values and their
valid-domain membership. Only the analytic concavity theorem remains an
external hypothesis; the result holds on the whole physical domain. -/
theorem Line.sound (L : Line) (h : L.check = true)
    (hconc : ConcaveOn ℝ (domain L.kind) (value L.kind)) :
    ∀ a ∈ domain L.kind,
      value L.kind a + (L.price : ℝ) * a < (L.intercept : ℝ) := by
  have hv : L.Valid := of_decide_eq_true h
  obtain ⟨hb, hc, ha, hbk, hck, hak, hba, hca, haa, hcheck⟩ := hv
  have vb := L.before.sound hb
  have vc := L.center.sound hc
  have va := L.after.sound ha
  have mb := L.before.in_domain hb
  have ma := L.after.in_domain ha
  rw [hbk, hba] at vb mb
  rw [hck, hca] at vc
  rw [hak, haa] at va ma
  push_cast at vb va mb ma
  intro a haDomain
  exact Energy.Analytic.ConcaveSecantSupport.sound L.certificate hcheck hconc mb ma vb vc va
    haDomain haDomain.1 haDomain.2.1

def ConcavityGoal : Prop :=
  ∀ kind, ConcaveOn ℝ (domain kind) (value kind)

end DiskCovering.N18.Lower.Classification.Capacity
