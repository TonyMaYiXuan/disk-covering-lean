module

public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N27.Lower.Classification.ClassifiedLower
open DiskCovering.Proof (NoStrictCover StrictCaseCover)

open DiskCovering.N27.Lower.Classification

abbrev Case := ↥parents
abbrev Model (R : ℝ) (_ρ : ℝ) := ActualCompetitor R
abbrev Realizes (R : ℝ) : ∀ ρ, Case → Model R ρ → Prop := ParentRealization R

abbrev CaseCoverGoal (R : ℝ) : Prop := StrictCaseCover 27 R (Realizes R)

abbrev CaseExclusionGoal (R : ℝ) : Prop :=
  ∀ ρ p C, ρ < R → Realizes R ρ p C → False

abbrev ParentExcluded (R : ℝ) (p : ParentDomain) : Prop :=
  ∀ C : ActualCompetitor R, C.interfaceCounts = p → False

abbrev CandidateLayerGoal (R : ℝ) : Prop := ∀ p ∈ candidateParents, ParentExcluded R p
abbrev PhaseLayerGoal (R : ℝ) : Prop := ∀ p ∈ phaseParents, ParentExcluded R p
abbrev OtherLayerGoal (R : ℝ) : Prop := ∀ p ∈ otherParents, ParentExcluded R p

/-- The three layers refute the parent assigned to the same actual competitor. -/
theorem case_exclusion_of_layers {R : ℝ}
    (candidate : CandidateLayerGoal R) (phase : PhaseLayerGoal R)
    (other : OtherLayerGoal R) : CaseExclusionGoal R := by
  intro _ p C _ hreal
  rcases DiskCovering.N27.Lower.Classification.parent_partition p.property with hc | hp | ho
  · exact candidate p.val hc C hreal.2
  · exact phase p.val hp C hreal.2
  · exact other p.val ho C hreal.2

theorem no_strict_cover_of_cases {R : ℝ}
    (classify : CaseCoverGoal R) (exclude : CaseExclusionGoal R) : NoStrictCover 27 R :=
  classify.no_strict_cover exclude

end DiskCovering.N27.Lower.Classification.ClassifiedLower
