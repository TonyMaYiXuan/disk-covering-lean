module

public import DiskCovering.N16.Lower.Classification.CaseRealization
meta import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.Input
meta import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.TargetIndices
meta import DiskCovering.N16.Lower.Classification.TargetIndices
public import DiskCovering.N16.Lower.Residual.FanForestData
meta import DiskCovering.N16.Lower.Residual.FanForestData

@[expose] public section

namespace DiskCovering.N16.Lower.Residual.Forest

open DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Lower.Classification (actual34)

/-- Check the original slots for the reduced fan domain. The candidate slot
must contain no tree. -/
def checkFanForest (cert : ForestCertificate) : Bool :=
  decide (cert.caseData.size = 176) && actual34.all (checkForestCaseSlot cert)

theorem checkFanForest_sound (cert : ForestCertificate)
    (hcheck : checkFanForest cert = true)
    (k : Fin 176) (htarget : k ∈ actual34)
    (hk : k ≠ Classification.Input.candidateCase)
    (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ)
    (hρ : ρ ≤ (Classification.Input.forceUpper : ℝ)) (hcase : CaseRealization k u z ρ) :
    False := by
  unfold checkFanForest at hcheck
  have hslot := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 k htarget
  exact checkForestCaseSlot_sound cert k hslot hk u z ρ hρ hcase

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actualFanForest_check : checkFanForest actualFanForestCertificate = true := by
  native_decide

end DiskCovering.N16.Lower.Residual.Forest
