module

public import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerArea

open Exact.Interval

/-- Source angles are multiples of π. Lengths are divided by the working radius. -/
noncomputable def gap (r a halfCount threeQuarterFaces : ℚ) : ℝ :=
  let Q := 1 / r
  let angle := Real.pi * (a : ℝ)
  let inner := (Q : ℝ) * Real.cos angle -
    Real.sqrt (1 - (Q : ℝ)^2 * Real.sin angle ^ 2)
  (halfCount : ℝ) * inner ^ 2 * Real.sin (Real.pi * ((2 * a : ℚ) : ℝ)) -
    (threeQuarterFaces : ℝ) * Real.sqrt 3

structure Witness where
  sine : Bounds
  cosine : Bounds
  doubleSine : Bounds
  radical : Bounds
  sqrtThree : Bounds

def radicand (Q : ℚ) (w : Witness) :=
  subBounds (pointBounds 1)
    (mulBounds (pointBounds (Q^2)) (mulBounds w.sine w.sine))

def inward (Q : ℚ) (w : Witness) :=
  subBounds (mulBounds (pointBounds Q) w.cosine) w.radical

def gapBounds (Q b f : ℚ) (w : Witness) :=
  let p := inward Q w
  subBounds (mulBounds (mulBounds (pointBounds b) (mulBounds p p)) w.doubleSine)
    (mulBounds (pointBounds f) w.sqrtThree)

/-- Outward endpoints are proposals. All endpoint and Taylor checks are repeated in Lean. -/
def check (r a b f lower : ℚ) (w : Witness) : Bool :=
  let Q := 1 / r
  Exact.Interval.RationalTrig50.checkSmallSinPi a w.sine &&
  Exact.Interval.RationalTrig50.checkSmallCosPi a w.cosine &&
  Exact.Interval.RationalTrig50.checkSmallSinPi (2*a) w.doubleSine &&
  decide (CheckSqrt (radicand Q w) w.radical) &&
  decide (CheckSqrt (pointBounds 3) w.sqrtThree) &&
  decide (lower < (gapBounds Q b f w).lo)

theorem sound {r a b f lower : ℚ} {w : Witness} (h : check r a b f lower w = true) :
    (lower : ℝ) < gap r a b f := by
  let Q : ℚ := 1 / r
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hs, hc⟩, hd⟩, hr⟩, ht⟩, hl⟩
  have s := Exact.Interval.RationalTrig50.checkSmallSinPi_sound hs
  have c := Exact.Interval.RationalTrig50.checkSmallCosPi_sound hc
  have d := Exact.Interval.RationalTrig50.checkSmallSinPi_sound hd
  have v := subBounds_contains (pointBounds_contains 1)
    (mulBounds_contains (pointBounds_contains (Q^2)) (mulBounds_contains s s))
  have r := Exact.Interval.sqrt hr v
  have t := Exact.Interval.sqrt ht (pointBounds_contains 3)
  have p := subBounds_contains (mulBounds_contains (pointBounds_contains Q) c) r
  have g := subBounds_contains
    (mulBounds_contains (mulBounds_contains (pointBounds_contains b) (mulBounds_contains p p)) d)
    (mulBounds_contains (pointBounds_contains f) t)
  have hlo : (lower : ℝ) < ((gapBounds Q b f w).lo : ℝ) := by exact_mod_cast hl
  exact hlo.trans_le (by simpa only [gap, gapBounds, inward, Q, Rat.cast_one,
    Rat.cast_ofNat, pow_two, Rat.cast_mul] using g.1)

end DiskCovering.N28.Lower.Classification.OwnerArea
