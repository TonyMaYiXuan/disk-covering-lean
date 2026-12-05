module

public import DiskCovering.N27.Lower.Classification.ParentReduction
public import DiskCovering.N27.Lower.Classification.BoundarySupportOrder

@[expose] public section

/-!
The full F₂ boundary removes the only missing case of the earlier
central-patch constructor.  At fourteen owners it first proves at least
nine shell labels; the deep root then gives ten block labels.  At fifteen
or more owners the original cardinal argument already applies.

Consequently the established central-patch boundary, with its original
inside and outside faces and its physical support labels, is available
for every strict competitor.  All later finite transports can use this
single interface without a supplied containment or winding premise.
-/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier CentralPatchBoundary ShortPaths
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The small-block fourteen-owner case is discharged by the complete
F₂ boundary and the one-charge-per-owner direction bound. -/
theorem all_deep_in_block : deepSites C.centers ⊆ C.block := by
  by_cases hB : 15 ≤ C.owners.card
  · exact C.all_deep_in_block_of_fifteen_le hB
  · exact C.all_deep_in_block_of_nine_shell
      (C.interfaceShell_ge_nine (by omega))

theorem outsideBlock_is_shell : C.outsideBlock ⊆ shellSites C.centers := by
  intro i hi
  have hiparts := Finset.mem_sdiff.mp hi
  by_contra hnot
  exact hiparts.2 (C.all_deep_in_block
    (Finset.mem_sdiff.mpr ⟨hiparts.1, hnot⟩))

/-- The deep labels counted by the 45-domain reduction are exactly all
actual deep sites, not just a separately chosen subset. -/
theorem blockDeep_eq_deepSites : C.blockDeep = deepSites C.centers := by
  ext i
  constructor
  · intro hi
    have h := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨C.block_subset_nonowners h.1, h.2⟩
  · intro hi
    exact Finset.mem_sdiff.mpr ⟨C.all_deep_in_block hi, (Finset.mem_sdiff.mp hi).2⟩

/-- The actual complete central boundary, with no supplied geometric
data or classification premise. -/
def actualBoundary : Data C.centers C.block :=
  C.centralBoundary C.all_deep_in_block

theorem actualBoundary_size : C.actualBoundary.size = C.interfaceShell.card :=
  C.actualBoundary.size_eq_shell_card

theorem actualBoundary_vertex_image :
    Finset.univ.image C.actualBoundary.vertex = C.interfaceShell :=
  C.actualBoundary.vertex_image

theorem actualBoundary_support_injective
    (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    Function.Injective C.actualBoundary.support := by
  apply C.nine_shell_physical_support_injective C.actualBoundary
  · exact C.actualBoundary_size.trans hk
  · exact hB

theorem actualBoundary_supportCycleIndex_injective
    (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    Function.Injective (C.supportCycleIndex C.actualBoundary) := by
  apply C.supportCycleIndex_injective C.actualBoundary
  · exact C.actualBoundary_size.trans hk
  · exact hB

/-- This is a shortest cyclic distance bound.  It does not impose a
direction on the support word, and therefore retains folded words. -/
theorem actualBoundary_support_neighbor_span
    (hB : C.owners.card = 14) (i : Fin C.actualBoundary.size) :
    cyclicSpan (C.supportCycleIndex C.actualBoundary i)
      (C.supportCycleIndex C.actualBoundary (finRotate C.actualBoundary.size i)) ≤ 2 := by
  have h := C.supportCycleIndex_neighbor_span C.actualBoundary i
  simpa only [hB] using h

/-- Skipping one shell edge gives a genuine three-edge center path:
support(i), shell(i+1), shell(i+2), support(i+2). The conclusion remains
a shortest cyclic distance, not a sum of directed increments. -/
theorem supportCycleIndex_two_step_span (D : Data C.centers C.block)
    (hB : C.owners.card ≤ 16) (i : Fin D.size) :
    cyclicSpan (C.supportCycleIndex D i)
      (C.supportCycleIndex D (finRotate D.size (finRotate D.size i))) ≤
        C.owners.card - 10 := by
  let j := finRotate D.size i
  let l := finRotate D.size j
  have hfirst : VoronoiAdjacent C.centers
      (C.ownerCycle.owner (C.supportCycleIndex D i)) (D.vertex j) := by
    rw [C.supportCycleIndex_label]
    exact C.central_support_right_adj D i
  have hmiddle : VoronoiAdjacent C.centers (D.vertex j) (D.vertex l) := by
    apply C.face_adjacency (D.outsideFace j)
    · rw [D.outside_vertices]
      exact Finset.mem_insert_self _ _
    · rw [D.outside_vertices]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact CentralPatchBoundary.Data.consecutive_ne C.prepared.normalizedCover D j
  have hlast : VoronoiAdjacent C.centers (D.vertex l)
      (C.ownerCycle.owner (C.supportCycleIndex D l)) := by
    rw [C.supportCycleIndex_label]
    obtain ⟨hne, p, ha, hb⟩ := C.central_support_left_adj D l
    exact ⟨hne.symm, p, hb, ha⟩
  let p : (VoronoiInteriorLink.siteGraph C.centers).Walk
      (C.ownerCycle.owner (C.supportCycleIndex D i))
      (C.ownerCycle.owner (C.supportCycleIndex D l)) :=
    .cons hfirst (.cons hmiddle (.cons hlast .nil))
  exact C.owner_three_edge_span hB p (by change 3 ≤ 3; omega)

end
end DiskCovering.N27.Classification.ActualCompetitor
