module

public import DiskCovering.N16.Lower.Classification.Geometry
public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Candidate.CaseReduction
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.Proof.BranchRefutation
public import DiskCovering.N16.Lower.Classification.CaseCover
public import DiskCovering.N16.Root.Completion
public import DiskCovering.N16.Lower.Candidate.Completion
public import DiskCovering.N16.Lower.Residual.FanCheck

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

open DiskCovering.N16.Root Residual.Forest Residual.FanForceData.Forest

open DiskCovering.N16.Lower.Candidate Residual.Forest Residual.FanForceData.Forest

private theorem residual_excluded :
    Proof.BranchRefutation.Excludes radius FanCaseRealization
      (fun _ k _ => k ≠ Input.candidateCase) := by
  apply Proof.BranchRefutation.excludes_of_checked
    (cert := actualFanForestCertificate) (check := checkFanForest)
    (inInput := fun _ k => k ∈ actual34)
    (inputRealization := fun ρ k (model : (Fin 16 → ℝ) × (ℕ → Point)) row =>
      row = k ∧ k ≠ Input.candidateCase ∧ CaseRealization row model.1 model.2 ρ)
  · intro ρ k model _ actual other
    exact ⟨k, actual.1, rfl, other, actual.2⟩
  · intro cert checked ρ k model row below member realization
    obtain ⟨same, different, placement⟩ := realization
    subst row
    exact checkFanForest_sound cert checked k member different model.1 model.2 ρ
      (force_upper_of_below_radius below) placement
  · exact actualFanForest_check

theorem no_strict_cover : NoStrictCover 16 radius := by
  apply actual_case_cover.no_strict_cover_of_candidate Input.candidateCase
  · intro ρ model hρ hmodel
    exact candidate_case_excluded_of_lower (DiskCovering.N16.Lower.Candidate.candidateGoal Root.rootGoal)
      candidate_reduction_of_case_realization model.1 model.2 ρ hmodel.2 hρ
  · intro ρ k model hk hρ hmodel
    exact residual_excluded ρ k model hρ hmodel hk

theorem global_lower : ∀ r, feasible 16 r → radius ≤ r :=
  fun _ h => lower_bound_of_no_strict_cover no_strict_cover h

end DiskCovering.N16.Lower.Classification
