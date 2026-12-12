module

public import DiskCovering.N18.Lower.Classification.CaseCover
public import DiskCovering.N18.Lower.Classification.CapFanExclusion

@[expose] public section

namespace DiskCovering.N18.Lower.Classification
open Root (radius)
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

open DiskCovering.N18.Lower.Classification.Census

theorem cap_fan_case_impossible (ρ : ℝ) (m : NormalForm) (M : CapFanCover ρ)
    (hρ : ρ < radius) (hM : CapFanRealization ρ m M) : False := by
  obtain ⟨rfl, hAdmissible⟩ := hM
  exact Residual.Forest.CensusDomain.model_impossible hρ hAdmissible M.2

theorem no_strict_cover : NoStrictCover 18 radius :=
  actual_case_cover.no_strict_cover cap_fan_case_impossible

theorem global_lower (r : ℝ) (hr : feasible 18 r) : radius ≤ r :=
  lower_bound_of_no_strict_cover no_strict_cover hr

end DiskCovering.N18.Lower.Classification
