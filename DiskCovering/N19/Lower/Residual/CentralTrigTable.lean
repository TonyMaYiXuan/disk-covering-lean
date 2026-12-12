module

public import DiskCovering.N19.Lower.Residual.CentralTrigEntry
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! Shared exact endpoint tables for the actual central range partition.
Each argument is measured in half-turns: the value is sin(π*x) or cos(π*x).
The zero endpoint is checked exactly; all other entries invoke the public
Taylor/π checker.  Boxes refer to these same finite entries by index. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigTable

open Exact.Interval

def Entry.checkCos (e : Entry) : Bool :=
  if e.argument = 0 then decide (e.bounds.lo ≤ 1 ∧ 1 ≤ e.bounds.hi)
  else Exact.Interval.RationalTrig.checkCosTurn (e.argument / 2) e.bounds.lo e.bounds.hi

def Entry.checkSin (e : Entry) : Bool :=
  if e.argument = 0 then decide (e.bounds.lo ≤ 0 ∧ 0 ≤ e.bounds.hi)
  else Exact.Interval.RationalTrig.checkSinTurn (e.argument / 2) e.bounds.lo e.bounds.hi

theorem Entry.cos_sound (e : Entry) (hc : e.checkCos = true) :
    Contains e.bounds (Real.cos (Real.pi * (e.argument : ℝ))) := by
  by_cases hz : e.argument = 0
  · have h : e.bounds.lo ≤ 1 ∧ 1 ≤ e.bounds.hi := by simpa [Entry.checkCos, hz] using hc
    simp only [hz, Rat.cast_zero, mul_zero, Real.cos_zero, Contains]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have h : Exact.Interval.RationalTrig.checkCosTurn (e.argument / 2) e.bounds.lo e.bounds.hi = true := by
      simpa only [Entry.checkCos, ite_eq_right hz] using hc
    have hv := Exact.Interval.RationalTrig.cosTurnBounds_sound (e.argument / 2) _ _ h
    have he : 2 * Real.pi * ((e.argument / 2 : ℚ) : ℝ) = Real.pi * (e.argument : ℝ) := by
      push_cast
      ring
    simpa only [he, Contains] using hv

theorem Entry.sin_sound (e : Entry) (hc : e.checkSin = true) :
    Contains e.bounds (Real.sin (Real.pi * (e.argument : ℝ))) := by
  by_cases hz : e.argument = 0
  · have h : e.bounds.lo ≤ 0 ∧ 0 ≤ e.bounds.hi := by simpa [Entry.checkSin, hz] using hc
    simp only [hz, Rat.cast_zero, mul_zero, Real.sin_zero, Contains]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have h : Exact.Interval.RationalTrig.checkSinTurn (e.argument / 2) e.bounds.lo e.bounds.hi = true := by
      simpa only [Entry.checkSin, ite_eq_right hz] using hc
    have hv := Exact.Interval.RationalTrig.sinTurnBounds_sound (e.argument / 2) _ _ h
    have he : 2 * Real.pi * ((e.argument / 2 : ℚ) : ℝ) = Real.pi * (e.argument : ℝ) := by
      push_cast
      ring
    simpa only [he, Contains] using hv

/-- Cosine monotonicity turns two checked endpoint values into the whole
real closed angle interval, including all partition split boundaries. -/
theorem cos_interval (lo hi : Entry) (hlo : lo.checkCos = true) (hhi : hi.checkCos = true)
    (h0 : 0 ≤ lo.argument) (h1 : hi.argument ≤ 1) {d : ℝ}
    (hd : (lo.argument : ℝ) ≤ d ∧ d ≤ (hi.argument : ℝ)) :
    Contains ⟨hi.bounds.lo, lo.bounds.hi⟩ (Real.cos (Real.pi * d)) := by
  have hl := lo.cos_sound hlo
  have hh := hi.cos_sound hhi
  have h0R : (0 : ℝ) ≤ lo.argument := by exact_mod_cast h0
  have h1R : (hi.argument : ℝ) ≤ 1 := by exact_mod_cast h1
  have hd0 : 0 ≤ d := h0R.trans hd.1
  have hd1 : d ≤ 1 := hd.2.trans h1R
  have hleft := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hd0)
    (by nlinarith [Real.pi_pos] : Real.pi * (hi.argument : ℝ) ≤ Real.pi)
    (mul_le_mul_of_nonneg_left hd.2 Real.pi_pos.le)
  have hright := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le h0R)
    (by nlinarith [Real.pi_pos] : Real.pi * d ≤ Real.pi)
    (mul_le_mul_of_nonneg_left hd.1 Real.pi_pos.le)
  exact ⟨hh.1.trans hleft, hright.trans hl.2⟩

/-- A checked sine value proves a lower bound for the actual arcsine.
The table argument stays on the principal monotone half-quadrant. -/
theorem arcsin_lower (e : Entry) (hc : e.checkSin = true)
    (he0 : 0 ≤ e.argument) (he1 : e.argument ≤ 1 / 2) {h : ℝ}
    (harg : (e.bounds.hi : ℝ) ≤ h) :
    Real.pi * (e.argument : ℝ) ≤ Real.arcsin h := by
  have hs := (e.sin_sound hc).2.trans harg
  have ha := Real.arcsin_le_arcsin hs
  have he0R : (0 : ℝ) ≤ e.argument := by exact_mod_cast he0
  have he1R : (e.argument : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (show (e.argument : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) from Rat.cast_le.mpr he1)
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi * (e.argument : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi * (e.argument : ℝ) ≤ Real.pi / 2)] at ha
  exact ha

end DiskCovering.N19.Lower.Residual.Hexagon.CentralTrigTable
