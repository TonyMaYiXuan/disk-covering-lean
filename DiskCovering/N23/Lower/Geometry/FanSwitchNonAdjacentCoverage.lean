module

public import DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentData

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentCoverage
open DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentData
noncomputable section

theorem radius_cover {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 3) :
    ∃ i : Fin 8, ((row i).radius.lower : ℝ) ≤ s ∧
      s ≤ ((row i).radius.upper : ℝ) := by
  by_cases h0 : s ≤ ((969 / 500) : ℝ)
  · refine ⟨0, ?_⟩
    have lower : (row (0 : Fin 8)).radius.lower = ((1 : ℚ) : ℚ) := by decide +kernel
    have upper : (row (0 : Fin 8)).radius.upper = (((969 / 500) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨hs.1,h0⟩
  by_cases h1 : s ≤ ((493 / 250) : ℝ)
  · refine ⟨1, ?_⟩
    have lower : (row (1 : Fin 8)).radius.lower = (((969 / 500) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (1 : Fin 8)).radius.upper = (((493 / 250) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h0).le,h1⟩
  by_cases h2 : s ≤ ((2007 / 1000) : ℝ)
  · refine ⟨2, ?_⟩
    have lower : (row (2 : Fin 8)).radius.lower = (((493 / 250) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (2 : Fin 8)).radius.upper = (((2007 / 1000) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h1).le,h2⟩
  by_cases h3 : s ≤ ((1027 / 500) : ℝ)
  · refine ⟨3, ?_⟩
    have lower : (row (3 : Fin 8)).radius.lower = (((2007 / 1000) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (3 : Fin 8)).radius.upper = (((1027 / 500) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h2).le,h3⟩
  by_cases h4 : s ≤ ((527 / 250) : ℝ)
  · refine ⟨4, ?_⟩
    have lower : (row (4 : Fin 8)).radius.lower = (((1027 / 500) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (4 : Fin 8)).radius.upper = (((527 / 250) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h3).le,h4⟩
  by_cases h5 : s ≤ ((2191 / 1000) : ℝ)
  · refine ⟨5, ?_⟩
    have lower : (row (5 : Fin 8)).radius.lower = (((527 / 250) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (5 : Fin 8)).radius.upper = (((2191 / 1000) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h4).le,h5⟩
  by_cases h6 : s ≤ ((2421 / 1000) : ℝ)
  · refine ⟨6, ?_⟩
    have lower : (row (6 : Fin 8)).radius.lower = (((2191 / 1000) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (6 : Fin 8)).radius.upper = (((2421 / 1000) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h5).le,h6⟩
  refine ⟨7, ?_⟩
  have lower : (row (7 : Fin 8)).radius.lower = (((2421 / 1000) : ℚ) : ℚ) := by decide +kernel
  have upper : (row (7 : Fin 8)).radius.upper = ((3 : ℚ) : ℚ) := by decide +kernel
  norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact ⟨(lt_of_not_ge h6).le,hs.2⟩

end
end DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentCoverage
