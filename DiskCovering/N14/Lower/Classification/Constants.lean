module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.N14.Root.Definition
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N14.Root.Definition

@[expose] public section
/-! The exact N14 geometric constants from the retained capacity proof.
Only the two fixed sine bounds are computed; their real meaning uses the
shared rational Taylor checker and its kernel soundness theorem. -/

namespace DiskCovering.N14.Lower.Classification
open Root (radius)

def radiusMajorantRat : ℚ := 331732034276234123 / 10 ^ 18
def responsibilityCapRat : ℚ := 2691 / 25000
def fourRodCapRat : ℚ := 5773 / 25000
def threeRodFootprintCapRat : ℚ := 293 / 625

noncomputable def radiusMajorant : ℝ := radiusMajorantRat
noncomputable def responsibilityCap : ℝ := responsibilityCapRat
noncomputable def fourRodCap : ℝ := fourRodCapRat
noncomputable def threeRodFootprintCap : ℝ := threeRodFootprintCapRat
noncomputable def coreRadius : ℝ := (1 - 3 * radiusMajorant) / 2

theorem radiusMajorant_pos : 0 < radiusMajorant := by
  norm_num [radiusMajorant, radiusMajorantRat]

theorem radiusMajorant_lt_one_third : radiusMajorant < 1 / 3 := by
  norm_num [radiusMajorant, radiusMajorantRat]

theorem responsibilityCap_pos : 0 < responsibilityCap := by
  norm_num [responsibilityCap, responsibilityCapRat]

theorem responsibilityCap_lt_one_ninth : responsibilityCap < 1 / 9 := by
  norm_num [responsibilityCap, responsibilityCapRat]

theorem coreRadius_pos : 0 < coreRadius := by
  dsimp [coreRadius]
  linarith [radiusMajorant_lt_one_third]

def structuralTrigCheck : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn (responsibilityCapRat / 2)
    (331752834725 / 10 ^ 12) (331752834726 / 10 ^ 12) &&
  Exact.Interval.RationalTrig.checkSinTurn (fourRodCapRat / 2)
    (663477120080 / 10 ^ 12) (663477120081 / 10 ^ 12)

theorem structuralTrigCheck_true : structuralTrigCheck = true := by
  native_decide

theorem radiusMajorant_lt_sin_responsibilityCap :
    radiusMajorant < Real.sin (Real.pi * responsibilityCap) := by
  have h := (Bool.and_eq_true_iff.mp structuralTrigCheck_true).1
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have he : 2 * Real.pi * ((responsibilityCapRat / 2 : ℚ) : ℝ) =
      Real.pi * responsibilityCap := by
    norm_num [responsibilityCap, responsibilityCapRat]
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by norm_num [radiusMajorant, radiusMajorantRat]) hs

theorem two_radiusMajorant_lt_sin_fourRodCap :
    2 * radiusMajorant < Real.sin (Real.pi * fourRodCap) := by
  have h := (Bool.and_eq_true_iff.mp structuralTrigCheck_true).2
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have he : 2 * Real.pi * ((fourRodCapRat / 2 : ℚ) : ℝ) =
      Real.pi * fourRodCap := by
    norm_num [fourRodCap, fourRodCapRat]
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by norm_num [radiusMajorant, radiusMajorantRat]) hs

def threeRodFootprintTrigCheck : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn (threeRodFootprintCapRat / 2)
    (995200110888 / 10 ^ 12) (995200110891 / 10 ^ 12)

theorem threeRodFootprintTrigCheck_true : threeRodFootprintTrigCheck=true := by
  native_decide

theorem three_radiusMajorant_lt_sin_threeRodFootprintCap :
    3*radiusMajorant<Real.sin (Real.pi*threeRodFootprintCap) := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _
    threeRodFootprintTrigCheck_true).1
  have he : 2*Real.pi*((threeRodFootprintCapRat/2 : ℚ) : ℝ)=
      Real.pi*threeRodFootprintCap := by
    norm_num [threeRodFootprintCap,threeRodFootprintCapRat]
    ring
  rw [he] at hs
  exact lt_of_lt_of_le (by norm_num [radiusMajorant,radiusMajorantRat]) hs

theorem short_cap_budget :
    7 * responsibilityCap + fourRodCap < 1 ∧
    2 * fourRodCap < 1 ∧ fourRodCap < 1 / 3 ∧
    81 / 50 - 3 * (1 - 7 * responsibilityCap) = (22011 / 25000 : ℝ) ∧
    (22011 / 25000 : ℝ) < 9 / 10 ∧ (9 / 10 + 1 / 12 : ℝ) < 1 := by
  norm_num [responsibilityCap, responsibilityCapRat, fourRodCap, fourRodCapRat]

/-- This is the same public P-root: the geometric majorant never selects
another root or defines the radius through an optimization problem. -/
theorem radius_lt_majorant (root : Root.RootGoal) : radius < radiusMajorant := by
  have hr := (Root.exactRoot_spec root).2.1
  change Root.exactRoot < radiusMajorant
  exact hr.trans (by norm_num [Root.Input.radiusHi, radiusMajorant, radiusMajorantRat])

end DiskCovering.N14.Lower.Classification
