module

public import DiskCovering.N27.Lower.Classification.CentralEnclosure
public import DiskCovering.N27.Lower.Classification.SupportPrices
public import DiskCovering.N27.Lower.Classification.Parents

@[expose] public section

/-!
Unconditional reduction of arbitrary strict competitors to the exact 45
owner-central parent counts.  The low-owner bound uses one direction cap
per physical owner, with the complete actual shell-ray theorem discharging
the former geometric input of the pricing argument.

The parent counts refer to the original owner set, the complete simple
shell, the original block's deep labels, and all remaining nonowners.
They are not a phase-word census or an identification with a residual row.
-/

namespace DiskCovering.N27.Classification

open scoped BigOperators
noncomputable section

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

theorem physical_direction_budget :
    Real.pi ≤ ∑ o ∈ SupportAccounting.used C.cycleSupportOwner,
      C.physicalSupportCharge o :=
  C.physical_direction_budget_of_shell_rays C.fullShell_ray_hit

/-- The sharp low-owner shell bound, from the actual disk covering alone. -/
theorem interfaceShell_ge_nine (hB : C.owners.card ≤ 15) :
    9 ≤ C.interfaceShell.card :=
  C.interfaceShell_ge_nine_of_shell_rays hB C.fullShell_ray_hit

/-- The original eight-shell exception is impossible even when an actual
deep site remains outside the central block.  No containment premise is
used: `fullShell_ray_hit` comes from the F₂ filling of the original block
faces and its complete frontier.  The outside labels are never moved into
the block or identified with its root. -/
theorem exceptionalEight_excluded
    (hcounts : C.interfaceCounts = ⟨14, 8, 1, 4⟩) : False := by
  have hB : C.owners.card = 14 := congrArg ParentDomain.owners hcounts
  have hk : C.interfaceShell.card = 8 := congrArg ParentDomain.shell hcounts
  have hlow := C.interfaceShell_ge_nine (by omega)
  omega

/-- The actual forty-five-parent entry explicitly consumes the exceptional
branch of the original reduction, including its original outside deep
label.  It is excluded by the unconditional frontier/price proof above. -/
theorem actual_parent_membership : C.interfaceCounts ∈ parents := by
  rcases C.actual_parent_or_eight_shell with hp | ⟨hexception, _outsideDeep⟩
  · exact hp
  · exact False.elim (C.exceptionalEight_excluded hexception)

theorem actual_cycle_counts_mem_parents :
    (⟨C.owners.card,C.boundaryCycleOfBlock.length,C.blockDeep.card,
      C.outsideBlock.card⟩ : ParentDomain) ∈ parents := by
  rw [← C.interfaceShell_card_eq_cycle_length]
  exact C.actual_parent_membership

theorem actual_eighteen_counts (hB : C.owners.card = 18) :
    C.interfaceCounts = ⟨18,8,1,0⟩ :=
  eighteen_unique C.actual_parent_membership hB

end ActualCompetitor

/-- The original arbitrary covering supplies a real prepared competitor
with positive radius slack and membership in one of the 45 exact parent
domains.  No symmetry, generic-position, shell, or direction premise is
required of the original centers. -/
theorem strict_cover_enters_parent {c : Fin 27 → Point} {r R : ℝ}
    (hc : covers 27 c r) (hr : r < R) (hR : R ≤ upperRadius) :
    ∃ C : ActualCompetitor R, r < C.coveringRadius ∧ C.interfaceCounts ∈ parents := by
  obtain ⟨C,hslack⟩ := actualCompetitor_of_strict_cover hc hr hR
  exact ⟨C,hslack,C.actual_parent_membership⟩





end
end DiskCovering.N27.Classification
