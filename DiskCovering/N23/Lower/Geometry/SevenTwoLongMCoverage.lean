module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongMData

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongMCoverage
open Energy.SupportCapacity Exact.Interval

open DiskCovering.N23.Lower.Geometry.SevenTwoLongMData
noncomputable section

theorem cover {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 5) :
    ∃ i : Fin 2,((row i).radius.lower : ℝ) ≤ s ∧ s ≤ ((row i).radius.upper : ℝ) := by
  by_cases h0 : s ≤ (17 / 8)
  · refine ⟨0,?_⟩
    have lower : (row (0 : Fin 2)).radius.lower = ((1 : ℚ) : ℚ) := by decide +kernel
    have upper : (row (0 : Fin 2)).radius.upper = ((17 / 8) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨hs.1,h0⟩
  refine ⟨1,?_⟩
  have lower : (row (1 : Fin 2)).radius.lower = (((17 / 8) : ℚ) : ℚ) := by decide +kernel
  have upper : (row (1 : Fin 2)).radius.upper = (5 : ℚ) := by decide +kernel
  norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact ⟨(lt_of_not_ge h0).le,hs.2⟩

end
end DiskCovering.N23.Lower.Geometry.SevenTwoLongMCoverage
