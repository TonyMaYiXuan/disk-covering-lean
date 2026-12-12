module

public import DiskCovering.N23.Lower.Geometry.FanSwitchFlankingData

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.FanSwitchFlankingCoverage
open DiskCovering.N23.Lower.Geometry.FanSwitchFlankingData
noncomputable section

theorem radius_cover {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 3) :
    ∃ i : Fin 11, ((row i).radius.lower : ℝ) ≤ s ∧
      s ≤ ((row i).radius.upper : ℝ) := by
  by_cases h0 : s ≤ ((19 / 10) : ℝ)
  · refine ⟨0, ?_⟩
    have lower : (row (0 : Fin 11)).radius.lower = ((1 : ℚ) : ℚ) := by decide +kernel
    have upper : (row (0 : Fin 11)).radius.upper = (((19 / 10) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨hs.1,h0⟩
  by_cases h1 : s ≤ ((2041 / 1000) : ℝ)
  · refine ⟨1, ?_⟩
    have lower : (row (1 : Fin 11)).radius.lower = (((19 / 10) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (1 : Fin 11)).radius.upper = (((2041 / 1000) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h0).le,h1⟩
  by_cases h2 : s ≤ ((41 / 20) : ℝ)
  · refine ⟨2, ?_⟩
    have lower : (row (2 : Fin 11)).radius.lower = (((2041 / 1000) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (2 : Fin 11)).radius.upper = (((41 / 20) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h1).le,h2⟩
  by_cases h3 : s ≤ ((1069 / 500) : ℝ)
  · refine ⟨3, ?_⟩
    have lower : (row (3 : Fin 11)).radius.lower = (((41 / 20) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (3 : Fin 11)).radius.upper = (((1069 / 500) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h2).le,h3⟩
  by_cases h4 : s ≤ ((1093 / 500) : ℝ)
  · refine ⟨4, ?_⟩
    have lower : (row (4 : Fin 11)).radius.lower = (((1069 / 500) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (4 : Fin 11)).radius.upper = (((1093 / 500) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h3).le,h4⟩
  by_cases h5 : s ≤ ((1111 / 500) : ℝ)
  · refine ⟨5, ?_⟩
    have lower : (row (5 : Fin 11)).radius.lower = (((1093 / 500) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (5 : Fin 11)).radius.upper = (((1111 / 500) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h4).le,h5⟩
  by_cases h6 : s ≤ ((1127 / 500) : ℝ)
  · refine ⟨6, ?_⟩
    have lower : (row (6 : Fin 11)).radius.lower = (((1111 / 500) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (6 : Fin 11)).radius.upper = (((1127 / 500) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h5).le,h6⟩
  by_cases h7 : s ≤ ((2289 / 1000) : ℝ)
  · refine ⟨7, ?_⟩
    have lower : (row (7 : Fin 11)).radius.lower = (((1127 / 500) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (7 : Fin 11)).radius.upper = (((2289 / 1000) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h6).le,h7⟩
  by_cases h8 : s ≤ ((467 / 200) : ℝ)
  · refine ⟨8, ?_⟩
    have lower : (row (8 : Fin 11)).radius.lower = (((2289 / 1000) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (8 : Fin 11)).radius.upper = (((467 / 200) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h7).le,h8⟩
  by_cases h9 : s ≤ ((97 / 40) : ℝ)
  · refine ⟨9, ?_⟩
    have lower : (row (9 : Fin 11)).radius.lower = (((467 / 200) : ℚ) : ℚ) := by decide +kernel
    have upper : (row (9 : Fin 11)).radius.upper = (((97 / 40) : ℚ) : ℚ) := by decide +kernel
    norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact ⟨(lt_of_not_ge h8).le,h9⟩
  refine ⟨10, ?_⟩
  have lower : (row (10 : Fin 11)).radius.lower = (((97 / 40) : ℚ) : ℚ) := by decide +kernel
  have upper : (row (10 : Fin 11)).radius.upper = ((3 : ℚ) : ℚ) := by decide +kernel
  norm_num only [lower, upper, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact ⟨(lt_of_not_ge h9).le,hs.2⟩

end
end DiskCovering.N23.Lower.Geometry.FanSwitchFlankingCoverage
