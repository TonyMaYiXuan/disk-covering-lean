module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongTData

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongTCoverage
open Energy.SupportCapacity Exact.Interval

open DiskCovering.N23.Lower.Geometry.SevenTwoLongTData
noncomputable section

theorem cover {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 5) :
    ∃ i : Fin 4,((row i).radius.lower : ℝ) ≤ s ∧ s ≤ ((row i).radius.upper : ℝ) := by
  by_cases h0 : s ≤ (2257 / 1000)
  · refine ⟨0,?_⟩
    have lower : (row (0 : Fin 4)).radius.lower = ((1 : ℚ) : ℚ) := by decide +kernel
    have upper : (row (0 : Fin 4)).radius.upper = ((2257 / 1000) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨hs.1,h0⟩
  by_cases h1 : s ≤ (291 / 125)
  · refine ⟨1,?_⟩
    have lower : (row (1 : Fin 4)).radius.lower = (((2257 / 1000) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (1 : Fin 4)).radius.upper = ((291 / 125) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h0).le,h1⟩
  by_cases h2 : s ≤ (2459 / 1000)
  · refine ⟨2,?_⟩
    have lower : (row (2 : Fin 4)).radius.lower = (((291 / 125) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (2 : Fin 4)).radius.upper = ((2459 / 1000) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h1).le,h2⟩
  refine ⟨3,?_⟩
  have lower : (row (3 : Fin 4)).radius.lower = (((2459 / 1000) : ℚ) : ℚ) := by decide +kernel
  have upper : (row (3 : Fin 4)).radius.upper = (5 : ℚ) := by decide +kernel
  norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact ⟨(lt_of_not_ge h2).le,hs.2⟩

end
end DiskCovering.N23.Lower.Geometry.SevenTwoLongTCoverage
