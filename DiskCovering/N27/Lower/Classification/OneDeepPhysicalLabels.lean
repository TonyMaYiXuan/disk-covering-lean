module

public import DiskCovering.N27.Lower.Classification.OneDeepFullStar
public import DiskCovering.N27.Lower.Classification.ActualPhaseNetwork

@[expose] public section

/-! The single-deep grammar is interpreted through the SAME common physical
labeling as all four phase parents. The only change of index is the equality
`blockDeep.card = 1`; the actual centers and original face witnesses do not
change. In particular no second source-dependent owner map is introduced. -/
namespace DiskCovering.N27.Classification.OneDeepPhysicalLabels

open UnitDiskVoronoi CentralPatchBoundary TwoLayerBoundaryCount
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def innerIndex (hd : C.blockDeep.card = 1) :
    Fin (D.size+1) → Fin (D.size+C.blockDeep.card) := Fin.cast (by omega)

theorem innerIndex_injective (hd : C.blockDeep.card = 1) :
    Function.Injective (innerIndex C D hd) := by
  intro a b he
  apply Fin.ext
  exact congrArg (fun i : Fin (D.size+C.blockDeep.card) => i.val) he

theorem unique_numbered_deep (hd : C.blockDeep.card = 1)
    (j : Fin C.blockDeep.card) : CentralBlockLabels.deep C j = C.originLabel := by
  have hj := CentralBlockLabels.deep_mem C j
  rw [C.oneDeep_blockDeep_eq_singleton hd, Finset.mem_singleton] at hj
  exact hj

/-- Every central grammar index is the corresponding common interface
index. This includes the unique deep label and the last shell label. -/
theorem inner_site_binding (hd : C.blockDeep.card = 1) (i : Fin (D.size+1)) :
    CentralBlockLabels.site C D (innerIndex C D hd i) = OneDeepGrammar.site C D i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hi : innerIndex C D hd (j.castAdd 1) = j.castAdd C.blockDeep.card := by
      apply Fin.ext
      rfl
    rw [hi, CentralBlockLabels.site_shell, OneDeepGrammar.site_shell]
  · intro j
    let j' : Fin C.blockDeep.card := Fin.cast hd.symm j
    have hi : innerIndex C D hd (Fin.natAdd D.size j) = Fin.natAdd D.size j' := by
      apply Fin.ext
      rfl
    rw [hi, CentralBlockLabels.site_deep, OneDeepGrammar.site_root]
    exact unique_numbered_deep C hd j'

theorem common_physical_binding (hd : C.blockDeep.card = 1) (i : Fin (D.size+1)) :
    ActualPhaseNetwork.site C D
      (Fin.natAdd C.ownerCycle.count (innerIndex C D hd i)) =
        OneDeepGrammar.site C D i := by
  simpa only [ActualPhaseNetwork.site, Fin.addCases_right] using
    inner_site_binding C D hd i

theorem common_center_binding (hd : C.blockDeep.card = 1) (i : Fin (D.size+1)) :
    ActualPhaseNetwork.center C D
      (Fin.natAdd C.ownerCycle.count (innerIndex C D hd i)) =
        C.centers (OneDeepGrammar.site C D i) :=
  congrArg C.centers (common_physical_binding C D hd i)

theorem common_adjacency_binding (hd : C.blockDeep.card = 1)
    (i j : Fin (D.size+1)) :
    OneDeepGrammar.adj (OneDeepShellOrder.Neighbors C D)
      (OneDeepGrammar.actualChords C D) i j = true ↔
      VoronoiAdjacent C.centers
        (ActualPhaseNetwork.site C D
          (Fin.natAdd C.ownerCycle.count (innerIndex C D hd i)))
        (ActualPhaseNetwork.site C D
          (Fin.natAdd C.ownerCycle.count (innerIndex C D hd j))) := by
  rw [common_physical_binding C D hd i, common_physical_binding C D hd j]
  exact OneDeepGrammar.actual_adj C D i j




end
end DiskCovering.N27.Classification.OneDeepPhysicalLabels
