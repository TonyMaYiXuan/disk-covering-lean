module

public import DiskCovering.N27.Lower.Classification.ActualParents

@[expose] public section

/-!
Compatibility outlets for the original actual parent partition.

`ParentModel` supplies the actual counts and `ActualParents` proves the
original eight-shell alternative, including its outside deep site.
This module adds the two arithmetic specializations;
it neither redeclares the actual counts nor changes their physical labels.
-/

namespace DiskCovering.N27.Classification

namespace ActualCompetitor

/-- The finite bridge for the actual-label partition.  The sharp geometric
shell bound remains visible in the statement until its continuous proof is
supplied; this is not an unconditional classification of all covers. -/
theorem interfaceCounts_mem_parents_of_shell_bound {R : ℝ} (C : ActualCompetitor R)
    (hshell : (if C.owners.card ≤ 15 then 9 else 8) ≤ C.interfaceShell.card) :
    C.interfaceCounts ∈ parents :=
  mem_parents_of_counts C.owners_range.1 C.owners_range.2 hshell
    C.blockDeep_pos C.actual_four_part_budget

/-- The B = 16, 17, 18 cardinal branches already reach their exact parent
counts.  A later geometric mesh still has to transport these original labels
to the phase libraries. -/
theorem interfaceCounts_mem_parents_of_sixteen_le {R : ℝ} (C : ActualCompetitor R)
    (howners : 16 ≤ C.owners.card) : C.interfaceCounts ∈ parents := by
  apply C.interfaceCounts_mem_parents_of_shell_bound
  simpa [show ¬ C.owners.card ≤ 15 by omega] using C.interfaceShell_ge_eight

end ActualCompetitor




end DiskCovering.N27.Classification
