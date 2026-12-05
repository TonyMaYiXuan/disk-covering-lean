module

public import DiskCovering.N27.Lower.PhaseClosure.Completion
public import DiskCovering.N27.Lower.ClassifiedLower

@[expose] public section

/-! Connect the four checked phase exclusions to the original parent table. -/
namespace DiskCovering.N27.Residual.PhaseLayerComplete

open Classification PhaseClosure

/-- The original 45-parent interface can consume this theorem directly
at its own exact root radius.  The radius itself is not redefined here. -/
theorem excluded (R : ℝ) (p : ParentDomain) (hp : p ∈ phaseParents)
    (C : ActualCompetitor R) (hcounts : C.interfaceCounts=p) : False := by
  have h := Completion.allFour
  simp only [phaseParents,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h.1 R C hcounts
  · exact h.2.1 R C hcounts
  · exact h.2.2.1 R C hcounts
  · exact h.2.2.2 R C hcounts

theorem all_phase_parents :
    ∀ (R : ℝ) (p : ParentDomain), p ∈ phaseParents →
      ∀ C : ActualCompetitor R, C.interfaceCounts=p → False := excluded



end DiskCovering.N27.Residual.PhaseLayerComplete

namespace DiskCovering.N27.Residual

/-- The four-phase proof supplies the classified layer for the chosen bound. -/
theorem phase_layer_complete (R : ℝ) : ClassifiedLower.PhaseLayerGoal R :=
  PhaseLayerComplete.excluded R


end DiskCovering.N27.Residual
