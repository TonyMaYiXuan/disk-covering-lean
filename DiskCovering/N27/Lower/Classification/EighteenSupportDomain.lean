module

public import DiskCovering.N27.Lower.Classification.SupportSecondPrice
public import DiskCovering.N27.Lower.Classification.OneDeepMass
public import DiskCovering.N27.Lower.Classification.OneDeepEndpoints

@[expose] public section

/-! The complete actual eighteen-owner input to the one-deep prices.
The common F₂ cycle, all physical support fibers, and the unique original
deep label are retained. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open SupportAccounting
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem eighteen_shell_card (hB : C.owners.card = 18) : C.interfaceShell.card = 8 :=
  congrArg ParentDomain.shell (C.actual_eighteen_counts hB)

theorem eighteen_boundary_length (hB : C.owners.card = 18) :
    C.boundaryCycleOfBlock.length = 8 :=
  C.interfaceShell_card_eq_cycle_length.symm.trans (C.eighteen_shell_card hB)

theorem eighteen_no_auxiliary (hB : C.owners.card = 18) : C.outsideBlock.card = 0 :=
  congrArg ParentDomain.auxiliary (C.actual_eighteen_counts hB)

/-- Exactly the two physical patterns consumed by the one-deep proof.
In particular a separate assumption excluding two repeated owners is not
hidden in the nine radius-band certificates. -/
theorem eighteen_support_patterns (hB : C.owners.card = 18) :
    (∀ o, multiplicity C.cycleSupportOwner o ≤ 2) ∧
      (((singles C.cycleSupportOwner).card = 8 ∧ (repeated C.cycleSupportOwner).card = 0) ∨
        ((singles C.cycleSupportOwner).card = 6 ∧ (repeated C.cycleSupportOwner).card = 1)) :=
  eight_eighteen_multiplicity_patterns_of_counts C.cycleSupportOwner
    (C.eighteen_boundary_length hB) hB C.actual_cycle_second_paid_bound

end
end DiskCovering.N27.Classification.ActualCompetitor
