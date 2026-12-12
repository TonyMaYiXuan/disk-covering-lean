module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongNData

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongNCoverage
open Energy.SupportCapacity Exact.Interval

open DiskCovering.N23.Lower.Geometry.SevenTwoLongNData
noncomputable section

theorem cover {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 5) :
    ∃ i : Fin 6,((row i).radius.lower : ℝ) ≤ s ∧ s ≤ ((row i).radius.upper : ℝ) := by
  by_cases h0 : s ≤ (2031 / 1000)
  · refine ⟨0,?_⟩
    have lower : (row (0 : Fin 6)).radius.lower = ((1 : ℚ) : ℚ) := by decide +kernel
    have upper : (row (0 : Fin 6)).radius.upper = ((2031 / 1000) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨hs.1,h0⟩
  by_cases h1 : s ≤ (529 / 250)
  · refine ⟨1,?_⟩
    have lower : (row (1 : Fin 6)).radius.lower = (((2031 / 1000) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (1 : Fin 6)).radius.upper = ((529 / 250) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h0).le,h1⟩
  by_cases h2 : s ≤ (219 / 100)
  · refine ⟨2,?_⟩
    have lower : (row (2 : Fin 6)).radius.lower = (((529 / 250) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (2 : Fin 6)).radius.upper = ((219 / 100) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h1).le,h2⟩
  by_cases h3 : s ≤ (2283 / 1000)
  · refine ⟨3,?_⟩
    have lower : (row (3 : Fin 6)).radius.lower = (((219 / 100) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (3 : Fin 6)).radius.upper = ((2283 / 1000) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h2).le,h3⟩
  by_cases h4 : s ≤ (633 / 250)
  · refine ⟨4,?_⟩
    have lower : (row (4 : Fin 6)).radius.lower = (((2283 / 1000) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (4 : Fin 6)).radius.upper = ((633 / 250) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h3).le,h4⟩
  refine ⟨5,?_⟩
  have lower : (row (5 : Fin 6)).radius.lower = (((633 / 250) : ℚ) : ℚ) := by decide +kernel
  have upper : (row (5 : Fin 6)).radius.upper = (5 : ℚ) := by decide +kernel
  norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact ⟨(lt_of_not_ge h4).le,hs.2⟩

end
end DiskCovering.N23.Lower.Geometry.SevenTwoLongNCoverage
