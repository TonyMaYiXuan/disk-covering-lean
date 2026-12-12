module

public import DiskCovering.N16.Lower.Classification.FanCertificateData
public import DiskCovering.N16.Lower.Classification.TargetIndices

@[expose] public section

namespace DiskCovering.N16.Lower.Classification

def removedFanTargets : List ℕ :=
  [123, 126, 151] ++ [132, 133]

/-- Every original model row of the restored fan has survived the
geometric exclusions. Negative-cycle rows are handled separately. -/
def RetainedFanModels (key : FanKey) : Prop :=
  ∀ row ∈ fanCertificateRows, row.key = key → ∀ m,
    row.witness = .model m → m.caseIndex ∉ removedFanTargets

/-- The five exclusions leave precisely the existing original 34 indices. -/
theorem fanTarget_remaining_ids :
    fanTargetIds.filter (fun k => !removedFanTargets.contains k) = actual34Indices := by
  decide +kernel

theorem actual34_of_retained_fan_target :
    ∀ k : Fin 176, k.val ∈ fanTargetIds → k.val ∉ removedFanTargets → k ∈ actual34 := by
  decide +kernel

theorem removed_fan_target_boundary12 : ∀ k ∈ removedFanTargets, 93 ≤ k := by
  decide +kernel

/-- An eleven-owner fan cannot have any of the five removed model indices. -/
theorem retained_fan_models_of_boundary11 (key : FanKey) (hb : key.boundary = 11) :
    RetainedFanModels key := by
  intro row hrow hkey m hmodel hremoved
  have hcheck := (List.all_eq_true.mp fanCertificateRows_checked) row hrow
  have hboundary : row.key.boundary = 11 := hkey ▸ hb
  have hcase : ¬ m.caseIndex < 93 :=
    Nat.not_lt.mpr (removed_fan_target_boundary12 _ hremoved)
  simp [fanRowCheck, hmodel, fanMapCheck, hboundary, hcase] at hcheck

end DiskCovering.N16.Lower.Classification
