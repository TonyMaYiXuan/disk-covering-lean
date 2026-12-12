module

public import DiskCovering.N23.Lower.Classification.B15SupportNoRepeat
public import DiskCovering.N23.Lower.Classification.SharedEarShadow

@[expose] public section

/-! R2 low root degrees are excluded using the actual seven distinct
support owners. Each short patch is bounded through its same original
ear and outside witnesses. No root-star template is an input. -/

namespace DiskCovering.N23.Lower.Residual.R2
open Root (gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open Classification.StrictVoronoiCover.OriginEarStar
open scoped Classical
noncomputable section

theorem root_degree_six_or_seven (D : StrictVoronoiCover) (hB : D.B = 15) :
    D.rootDegree = 6 ∨ D.rootDegree = 7 := by
  let S := D.chosenOriginStar
  let hz := single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
  have hb := shared_shadow_budget D S hz (D.b15_support_injective hB)
    (b15_all_patches_short D S hB hz)
  rcases b15_full_charge_face_counts D S hB with h | h | h | h
  · rw [h.2.1,h.2.2,hB] at hb
    norm_num [gapCap] at hb
  · rw [h.2.1,h.2.2,hB] at hb
    norm_num [gapCap] at hb
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem root_degree_four_excludes (D : StrictVoronoiCover)
    (hB : D.B = 15) (hdegree : D.rootDegree = 4) : False := by
  rcases root_degree_six_or_seven D hB with h | h <;> omega

theorem root_degree_five_excludes (D : StrictVoronoiCover)
    (hB : D.B = 15) (hdegree : D.rootDegree = 5) : False := by
  rcases root_degree_six_or_seven D hB with h | h <;> omega

end
end DiskCovering.N23.Lower.Residual.R2
