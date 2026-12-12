module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
Exact constants for the N15 structural reduction.  The constants have the
same values as the offline certificate generator.  The finite gates
only perform rational arithmetic; their real interpretation is supplied by
`RationalTrig.sinTurnBounds_sound`.

The rational checks are interpreted by the shared trigonometric bounds.
-/

namespace DiskCovering.N15.Lower.Classification

def radiusMajorantRat : ℚ := 318142930859264 / 10^15
def responsibilityCapRat : ℚ := 10306 / 100000
def fourRodCapRat : ℚ := 21954 / 100000
def sixRodCapRat : ℚ := 81 / 200

noncomputable def radiusMajorant : ℝ := radiusMajorantRat
noncomputable def responsibilityCap : ℝ := responsibilityCapRat
noncomputable def fourRodCap : ℝ := fourRodCapRat
noncomputable def sixRodCap : ℝ := sixRodCapRat

theorem radiusMajorant_pos : 0 < radiusMajorant := by
  norm_num [radiusMajorant, radiusMajorantRat]

theorem radiusMajorant_lt_one_third : radiusMajorant < 1 / 3 := by
  norm_num [radiusMajorant, radiusMajorantRat]

theorem responsibilityCap_pos : 0 < responsibilityCap := by
  norm_num [responsibilityCap, responsibilityCapRat]

theorem responsibilityCap_lt_one_ninth : responsibilityCap < 1 / 9 := by
  norm_num [responsibilityCap, responsibilityCapRat]

def structuralTrigCheck : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn (responsibilityCapRat / 2)
    (318145341181 / 10^12) (318145341182 / 10^12) &&
  Exact.Interval.RationalTrig.checkSinTurn (fourRodCapRat / 2)
    (636309830713 / 10^12) (636309830714 / 10^12) &&
  Exact.Interval.RationalTrig.checkSinTurn (1 / 18)
    (342020143325 / 10^12) (342020143326 / 10^12) &&
  Exact.Interval.RationalTrig.checkSinTurn (sixRodCapRat / 2)
    (955793014798 / 10^12) (955793014799 / 10^12) &&
  Exact.Interval.RationalTrig.checkSinTurn (24 / 125)
    (934328942456 / 10^12) (934328942457 / 10^12)

theorem structuralTrigCheck_true : structuralTrigCheck = true := by
  native_decide

private theorem structuralTrigCheck_parts
    (h : structuralTrigCheck = true) :
    Exact.Interval.RationalTrig.checkSinTurn (responsibilityCapRat / 2)
      (318145341181 / 10^12) (318145341182 / 10^12) = true ∧
    Exact.Interval.RationalTrig.checkSinTurn (fourRodCapRat / 2)
      (636309830713 / 10^12) (636309830714 / 10^12) = true ∧
    Exact.Interval.RationalTrig.checkSinTurn (1 / 18)
      (342020143325 / 10^12) (342020143326 / 10^12) = true ∧
    Exact.Interval.RationalTrig.checkSinTurn (sixRodCapRat / 2)
      (955793014798 / 10^12) (955793014799 / 10^12) = true ∧
    Exact.Interval.RationalTrig.checkSinTurn (24 / 125)
      (934328942456 / 10^12) (934328942457 / 10^12) = true := by
  simpa only [structuralTrigCheck, Bool.and_eq_true, and_assoc] using h

theorem radiusMajorant_lt_sin_responsibilityCap :
    radiusMajorant < Real.sin (Real.pi * responsibilityCap) := by
  have h := (structuralTrigCheck_parts structuralTrigCheck_true).1
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have he : 2 * Real.pi * ((responsibilityCapRat / 2 : ℚ) : ℝ) =
      Real.pi * responsibilityCap := by
    norm_num [responsibilityCap, responsibilityCapRat]
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by
    norm_num [radiusMajorant, radiusMajorantRat]) hs

theorem two_radiusMajorant_lt_sin_fourRodCap :
    2 * radiusMajorant < Real.sin (Real.pi * fourRodCap) := by
  have h := (structuralTrigCheck_parts structuralTrigCheck_true).2.1
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have he : 2 * Real.pi * ((fourRodCapRat / 2 : ℚ) : ℝ) =
      Real.pi * fourRodCap := by
    norm_num [fourRodCap, fourRodCapRat]
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by
    norm_num [radiusMajorant, radiusMajorantRat]) hs

theorem radiusMajorant_lt_sin_pi_div_nine :
    radiusMajorant < Real.sin (Real.pi / 9) := by
  have h := (structuralTrigCheck_parts structuralTrigCheck_true).2.2.1
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have he : 2 * Real.pi * ((1 / 18 : ℚ) : ℝ) = Real.pi / 9 := by
    norm_num
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by
    norm_num [radiusMajorant, radiusMajorantRat]) hs

theorem three_radiusMajorant_lt_sin_sixRodCap :
    3 * radiusMajorant < Real.sin (Real.pi * sixRodCap) := by
  have h := (structuralTrigCheck_parts structuralTrigCheck_true).2.2.2.1
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have he : 2 * Real.pi * ((sixRodCapRat / 2 : ℚ) : ℝ) =
      Real.pi * sixRodCap := by
    norm_num [sixRodCap, sixRodCapRat]
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by
    norm_num [radiusMajorant, radiusMajorantRat]) hs

theorem two_radiusMajorant_quotient_lt_sin :
    2 * radiusMajorant / (1 - radiusMajorant) <
      Real.sin (Real.pi * (48 / 125 : ℝ)) := by
  have h := (structuralTrigCheck_parts structuralTrigCheck_true).2.2.2.2
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have he : 2 * Real.pi * ((24 / 125 : ℚ) : ℝ) =
      Real.pi * (48 / 125 : ℝ) := by
    norm_num
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by
    norm_num [radiusMajorant, radiusMajorantRat]) hs

theorem short_cap_budget :
    7 * responsibilityCap + fourRodCap < 1 ∧
    2 * fourRodCap < 1 ∧ fourRodCap < 1 / 3 ∧
    sixRodCap + 5 * responsibilityCap < 1 ∧ sixRodCap < 1 / 2 := by
  norm_num [responsibilityCap, responsibilityCapRat, fourRodCap,
    fourRodCapRat, sixRodCap, sixRodCapRat]

theorem average_responsibility_samples :
    (2415 / 100000 : ℝ) ≤ (1 - 9 * responsibilityCap) / 3 ∧
    (585 / 10000 : ℝ) ≤ (1 - 8 * responsibilityCap) / 3 ∧
    (9286 / 100000 : ℝ) ≤ (1 - 7 * responsibilityCap) / 3 ∧
    (954 / 10000 : ℝ) ≤ (1 - 6 * responsibilityCap) / 4 := by
  norm_num [responsibilityCap, responsibilityCapRat]

end DiskCovering.N15.Lower.Classification
