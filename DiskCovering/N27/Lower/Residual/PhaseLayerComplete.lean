module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.Completion
public import DiskCovering.N27.Lower.Classification.ClassifiedLower

@[expose] public section

/-! Connect the four checked phase exclusions to the original parent table. -/
namespace DiskCovering.N27.Lower.Residual.PhaseLayerComplete

open DiskCovering.N27.Lower.Classification

/-- The original 45-parent interface can consume this theorem directly
at its own exact root radius.  The radius itself is not redefined here. -/
theorem excluded (R : ℝ) (p : ParentDomain) (hp : p ∈ phaseParents)
    (C : ActualCompetitor R) (hcounts : C.interfaceCounts=p) : False := by
  have h := PhaseClosure.Completion.allFour
  simp only [phaseParents,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h.1 R C hcounts
  · exact h.2.1 R C hcounts
  · exact h.2.2.1 R C hcounts
  · exact h.2.2.2 R C hcounts

theorem all_phase_parents :
    ∀ (R : ℝ) (p : ParentDomain), p ∈ phaseParents →
      ∀ C : ActualCompetitor R, C.interfaceCounts=p → False := excluded



end DiskCovering.N27.Lower.Residual.PhaseLayerComplete

namespace DiskCovering.N27.Lower.Residual

/-- The four-phase proof supplies the classified layer for the chosen bound. -/
theorem phase_layer_complete (R : ℝ) : DiskCovering.N27.Lower.Classification.ClassifiedLower.PhaseLayerGoal R :=
  PhaseLayerComplete.excluded R


end DiskCovering.N27.Lower.Residual
