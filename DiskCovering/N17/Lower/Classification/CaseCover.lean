module

public import DiskCovering.N17.Lower.Classification.BranchCounts
public import DiskCovering.Proof.BranchRefutation

@[expose] public section

namespace DiskCovering.N17.Lower.Classification
open Root (radius)
open DiskCovering.Proof (StrictCaseCover)

abbrev SupportedCover (ρ : ℝ) := Σ G : PreparedCover ρ, SupportedCycle G

/-- Both counts describe the same prepared cover as the supporting cycle. -/
def BoundaryRealization (ρ : ℝ) (k : Fin 3) (M : SupportedCover ρ) : Prop :=
  M.1.boundaryCount = 11 + k.val ∧ M.1.innerCount = 6 - k.val

private theorem supported_cover_enters_branch (ρ : ℝ) (M : SupportedCover ρ) :
    ∃ k, BoundaryRealization ρ k M := by
  rcases M.1.branch_counts with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem prepared_cover_enters_branch (ρ : ℝ) (G : PreparedCover ρ) :
    ∃ (k : Fin 3) (S : SupportedCycle G), BoundaryRealization ρ k ⟨G, S⟩ := by
  obtain ⟨S⟩ := G.supported_cycle_exists
  obtain ⟨k, h⟩ := supported_cover_enters_branch ρ ⟨G, S⟩
  exact ⟨k, S, h⟩

theorem actual_case_cover : StrictCaseCover 17 radius BoundaryRealization := by
  apply Proof.BranchRefutation.caseCover_of_prepared
  · intro c r hc hr
    obtain ⟨ρ, hrρ, ⟨G⟩⟩ := strict_cover_to_prepared hc hr
    obtain ⟨S⟩ := G.supported_cycle_exists
    exact ⟨ρ, ⟨G, S⟩, hrρ, G.radius_lt⟩
  · exact fun ρ M _ => supported_cover_enters_branch ρ M

end DiskCovering.N17.Lower.Classification
