module

public import DiskCovering.N27.Lower.Classification.CircleEight
public import DiskCovering.N27.Lower.Classification.ParentModel
public import DiskCovering.N27.Lower.Classification.PhysicalPriceCover

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open CentralBarrier

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- Once the sharp shell bound is supplied, the finite census applies to
the four sets of actual labels. -/
theorem interfaceCounts_mem_parents_of_low_owner_shell
    (hlow : C.owners.card ≤ 15 → 9 ≤ C.interfaceShell.card) :
    C.interfaceCounts ∈ parents := by
  apply mem_parents_of_counts C.owners_range.1 C.owners_range.2
    _ C.blockDeep_pos C.actual_four_part_budget
  split_ifs with h
  · exact hlow h
  · exact C.interfaceShell_ge_eight

/-- Outside the census the counts are forced, and at least one of the
four outside labels is an actual deep site. -/
theorem actual_parent_or_eight_shell :
    C.interfaceCounts ∈ parents ∨
      (C.interfaceCounts = ⟨14, 8, 1, 4⟩ ∧
        ∃ i ∈ C.outsideBlock, i ∈ deepSites C.centers) := by
  by_cases hk : 9 ≤ C.interfaceShell.card
  · exact Or.inl (C.interfaceCounts_mem_parents_of_low_owner_shell fun _ => hk)
  by_cases hB : 15 < C.owners.card
  · exact Or.inl (C.interfaceCounts_mem_parents_of_low_owner_shell fun h => by omega)
  have hB' : C.owners.card ≤ 15 := by omega
  by_cases h15 : 15 ≤ C.owners.card
  · exact False.elim (hk (C.nine_shell_of_boundary (C.boundary_of_fifteen_le h15) hB'))
  have hnotDeep : ¬ (∀ i ∈ deepSites C.centers, i ∈ C.block) := by
    intro hdeep
    exact hk (C.nine_shell_of_boundary (C.centralBoundary hdeep) hB')
  have hfewer : ¬ C.nonowners.card < C.block.card + 4 :=
    fun h => hnotDeep (C.all_deep_in_block_of_count h)
  have hb := C.owners_range.1
  have hs := C.interfaceShell_ge_eight
  have hd := C.blockDeep_pos
  have hblock := C.interfaceShell_add_deep
  have hsplit := C.block_add_outside
  have hbudget := C.actual_four_part_budget
  right
  refine ⟨?_, ?_⟩
  · unfold interfaceCounts
    congr 1 <;> omega
  · push Not at hnotDeep
    obtain ⟨i, hi, hout⟩ := hnotDeep
    exact ⟨i, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hout⟩, hi⟩

end
end DiskCovering.N27.Classification.ActualCompetitor
