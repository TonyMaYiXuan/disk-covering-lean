module

public import DiskCovering.N16.Lower.Classification.FanNineOwner
public import DiskCovering.N16.Lower.Classification.FanOuterEar
public import DiskCovering.N16.Lower.Classification.FanTargetRelations

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

/-- The actual B12 face rows and the owner rotation disallow every model
row whose original case number was removed from the fan classification. -/
theorem b12_retained_fan_models (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (key : FanKey) (rotation : Fin s.B) (site : ℕ → Fin 16)
    (houter : ∀ i < s.B, (site i).val = (rotation.val+i)%s.B)
    (hfaces : ∀ f ∈ fanFaces key, ∃ h : Fin s.faces.length,
      ∀ v ∈ faceVertices f, (site v).val ∈ faceVertices (s.faces.get h)) :
    RetainedFanModels key := by
  intro row hrow hkey model hmodel hcase
  simp only [removedFanTargets, List.mem_append] at hcase
  rcases hcase with hnine | hear
  · exact fan_nine_owner_excluded ρ s hB key rotation site houter hfaces
      row hrow hkey model hmodel hnine
  · exact fan_outer_ear_excluded ρ s hB key rotation site houter hfaces
      row hrow hkey model hmodel hear

end DiskCovering.N16.Lower.Classification
