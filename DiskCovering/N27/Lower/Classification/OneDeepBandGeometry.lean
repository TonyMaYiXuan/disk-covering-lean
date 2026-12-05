module

public import DiskCovering.N27.Lower.Classification.EighteenSupportDomain
public import DiskCovering.N27.Lower.Classification.OneDeepRows

@[expose] public section

/-! The actual shared deep radius selects one complete price row. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open OneDeepRows OneDeepPriceData HarmonicCircleMass
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem oneDeep_mem_band (hdeep : C.blockDeep.card = 1) :
    ∃ i : Fin 9, length C.scaledDeep ∈
      Set.Icc ((bands i).low : ℝ) ((bands i).high : ℝ) := by
  apply bands_cover
  rw [eccentricity_cast]
  exact ⟨length_nonneg _, C.scaledDeep_eccentricity hdeep⟩

theorem oneDeep_row_star_budget (hdeep : C.blockDeep.card = 1) (i : Fin 10)
    (hband : length C.scaledDeep ∈ Set.Icc ((rows i).low : ℝ) ((rows i).high : ℝ)) :
    Real.pi ≤ ∑ j ∈ C.interfaceShell, C.starMass (rows i).linear (rows i).quadratic j := by
  obtain ⟨hlow, horder, hhigh, hc, hden, hp, hs, hm1, hm1u,
    hm2, hm2u, hcount, howners, hmass, hbudget⟩ := (rows i).check_sound (row_check i)
  have hcR : (0 : ℝ) < (rows i).quadratic := by exact_mod_cast hc
  have hhR : (0 : ℝ) ≤ (rows i).high := by exact_mod_cast (hlow.trans horder)
  apply C.oneDeep_starMass_budget hdeep (rows i).linear (rows i).quadratic
    (rows i).high hcR hhR
  · rw [← length_sq C.scaledDeep]
    nlinarith [length_nonneg C.scaledDeep, hband.2]
  · exact ((rows i).density_positive (row_check i)).le

theorem oneDeep_distinct_row_star_budget (hdeep : C.blockDeep.card = 1) :
    Real.pi ≤ ∑ j ∈ C.interfaceShell, C.starMass (rows 0).linear (rows 0).quadratic j := by
  apply C.oneDeep_row_star_budget hdeep 0
  constructor
  · simpa [rows] using length_nonneg C.scaledDeep
  · have h := C.scaledDeep_eccentricity hdeep
    simp only [rows]
    norm_num [OneDeepMass.eccentricity, OneDeepMass.outerRadius,
      upperRadius, upperRadiusQ] at h ⊢
    exact h

end
end DiskCovering.N27.Classification.ActualCompetitor
