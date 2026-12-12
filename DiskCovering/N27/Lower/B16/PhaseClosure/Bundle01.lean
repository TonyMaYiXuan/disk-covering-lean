module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalPhysicalWord
public import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasNine
public import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasTen
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent

@[expose] public section

section
/-! The original B16 word reductions for a FIXED physical word binding.
Every source exclusion uses A.relabel, whose label field is explicitly the
canonical physical map. Neither the cyclic lift, canonical word nor owner
frame is reselected between inherited and joint-path exclusions. -/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16PhysicalWordFrontier

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi Residual.PhaseClosure.ActualCanonicalPhysicalWord
open Classification.SupportRunOrder
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} {C : ActualCompetitor R}
  {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block}
  {L : ActualSupportLift C D} (A : Binding C D L)

theorem avoids_inherited (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) (i : Fin 5636) :
    (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMaps.row i).word ≠ Residual.PhaseClosure.ActualCanonicalTarget.word C D A.f := by
  intro hword
  have r : Residual.PhaseClosure.FrameGraphTransport.Relabel (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMaps.row i).target
      (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount A.base) A.reverse := by
    change Residual.PhaseClosure.FrameGraphTransport.Relabel
      (Residual.PhaseClosure.CanonicalOII.graph 16 (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMaps.row i).word) _ _ _
    rw [hword]
    exact A.relabel hcount hsize ha
  exact DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportPhaseBatchMaps.actual_excluded i (Fin.cast hcount A.base) A.reverse
    (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) r
    (Residual.PhaseClosure.ActualPhaseTarget.realization C D hcount hsize)

theorem in_original_remaining (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) (hk : D.size=9 ∨ D.size=10) :
    ∃ j : Fin (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining D.size).size,
      (DiskCovering.N27.Lower.B16.PhaseClosure.B16SupportRemainingData.remaining D.size)[j.val] = A.f.index.val := by
  let index : Fin (Classification.SupportWordData.table 16 D.size).size :=
    Fin.cast (congrArg (fun B => (Classification.SupportWordData.table B D.size).size) hcount) A.f.index
  have hw : Residual.PhaseClosure.ActualCanonicalTarget.word C D A.f =
      List.ofFn (Classification.SupportWordCensus.sourceWord 16 D.size index) :=
    DiskCovering.N27.Lower.B16.PhaseClosure.B16ActualSupportReduction.source_word_cast hcount A.f.index
  rcases DiskCovering.N27.Lower.B16.PhaseClosure.B16ActualSupportReduction.routes_complete hk index with ⟨j,hj⟩ | ⟨i,hi⟩
  · exact ⟨j,hj⟩
  · exact (avoids_inherited A hcount hsize ha i (hi.trans hw.symm)).elim

theorem in_joint_frontier {k : ℕ} (family : DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasReduction.Family k)
    (hc : family.check=true) (hk : D.size=k) (hn : k=9 ∨ k=10)
    (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    ∃ t : Fin family.remaining.size, family.remaining[t.val] = A.f.index.val := by
  subst k
  obtain ⟨j,hj⟩ := in_original_remaining A hcount hsize ha hn
  let index : Fin (Classification.SupportWordData.table 16 D.size).size :=
    Fin.cast (congrArg (fun B => (Classification.SupportWordData.table B D.size).size) hcount) A.f.index
  have hw : Residual.PhaseClosure.ActualCanonicalTarget.word C D A.f =
      List.ofFn (Classification.SupportWordCensus.sourceWord 16 D.size index) :=
    DiskCovering.N27.Lower.B16.PhaseClosure.B16ActualSupportReduction.source_word_cast hcount A.f.index
  rcases family.route_sound hc j index hj with ⟨t,ht⟩ | ⟨r,hr⟩
  · exact ⟨t,ht⟩
  · have mapping : Residual.PhaseClosure.FrameGraphTransport.Relabel (Residual.PhaseClosure.CanonicalOII.graph 16 (family.row r).word)
        (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount A.base) A.reverse := by
      rw [hr,←hw]
      exact A.relabel hcount hsize ha
    exact ((family.row r).actual_excluded (family.rows_checked hc r)
      (Fin.cast hcount A.base) A.reverse (Residual.PhaseClosure.ActualPhaseTarget.target C D hcount hsize)
      mapping (Residual.PhaseClosure.ActualPhaseTarget.realization C D hcount hsize)).elim

/-- Same supplied L, all frame formulas and original OII bindings retained,
and the exact original 825-word frontier index is a conclusion. -/
theorem nine_of_lift (C : ActualCompetitor R)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (L : ActualSupportLift C D)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hk : D.size=9) (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    ∃ A : Binding C D L, ∃ t : Fin DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family.remaining.size,
      DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family.remaining[t.val] = A.f.index.val := by
  obtain ⟨A⟩ := actual_binding_of_lift C D hp L
  exact ⟨A,in_joint_frontier A DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.checked
    hk (Or.inl rfl) hcount hsize ha⟩

/-- The identical fixed-map reduction for the other B16 parent. -/
theorem ten_of_lift (C : ActualCompetitor R)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (L : ActualSupportLift C D)
    (hp : Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hk : D.size=10) (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    ∃ A : Binding C D L, ∃ t : Fin DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family.remaining.size,
      DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family.remaining[t.val] = A.f.index.val := by
  obtain ⟨A⟩ := actual_binding_of_lift C D hp L
  exact ⟨A,in_joint_frontier A DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.checked
    hk (Or.inr rfl) hcount hsize ha⟩

/-- First parent, count-only entrance. The returned D and L are the ones
to use for every later central graph and actual outer sector. -/
theorem first_parent (C : ActualCompetitor R) (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.first) :
    ∃ (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
      (_hcount : C.ownerCycle.count=16)
      (_hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27),
      D.size=9 ∧ ∃ L : ActualSupportLift C D, ∃ A : Binding C D L,
        ∃ t : Fin DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family.remaining.size,
          DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family.remaining[t.val] = A.f.index.val := by
  have hB : C.owners.card=16 := h.1
  have hs : C.interfaceShell.card=9 := h.2.1
  have ha : C.outsideBlock.card=0 := h.2.2.2
  have h15 : 15 ≤ C.owners.card := by omega
  let D := C.boundary_of_fifteen_le h15
  have hk : D.size=9 := D.size_eq_shell_card.trans hs
  have hcount : C.ownerCycle.count=16 := C.ownerCycle_count.trans hB
  have hsize := Classification.ActualPhaseNetwork.four_parent_size C D Residual.PhaseClosure.Goals.first (Or.inl rfl) h
  have hp : Classification.SupportPatternBounds.Parent C.owners.card D.size := Or.inl ⟨hB,hk⟩
  obtain ⟨L⟩ := Classification.SupportRunOrder.actual_support_lift C D
    (C.all_deep_in_block_of_fifteen_le h15)
  exact ⟨D,hcount,hsize,hk,L,nine_of_lift C D L hp hk hcount hsize ha⟩

/-- Second parent with the identical retained physical interface. -/
theorem second_parent (C : ActualCompetitor R) (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.second) :
    ∃ (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
      (_hcount : C.ownerCycle.count=16)
      (_hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27),
      D.size=10 ∧ ∃ L : ActualSupportLift C D, ∃ A : Binding C D L,
        ∃ t : Fin DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family.remaining.size,
          DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family.remaining[t.val] = A.f.index.val := by
  have hB : C.owners.card=16 := h.1
  have hs : C.interfaceShell.card=10 := h.2.1
  have ha : C.outsideBlock.card=0 := h.2.2.2
  have h15 : 15 ≤ C.owners.card := by omega
  let D := C.boundary_of_fifteen_le h15
  have hk : D.size=10 := D.size_eq_shell_card.trans hs
  have hcount : C.ownerCycle.count=16 := C.ownerCycle_count.trans hB
  have hsize := Classification.ActualPhaseNetwork.four_parent_size C D Residual.PhaseClosure.Goals.second (Or.inr (Or.inl rfl)) h
  have hp : Classification.SupportPatternBounds.Parent C.owners.card D.size := Or.inr (Or.inl ⟨hB,hk⟩)
  obtain ⟨L⟩ := Classification.SupportRunOrder.actual_support_lift C D
    (C.all_deep_in_block_of_fifteen_le h15)
  exact ⟨D,hcount,hsize,hk,L,ten_of_lift C D L hp hk hcount hsize ha⟩








end
end DiskCovering.N27.Lower.B16.PhaseClosure.B16PhysicalWordFrontier
end

section
/-! The original B16 whole-word reductions are consumers of the common
actual parent.  Keeping this extension separate lets the two B17 parents
use the same physical entrance without importing a B16 source family.
The declarations, original keys and fixed P.A map are unchanged. -/
namespace DiskCovering.N27.Lower.B16.PhaseClosure.ActualCanonicalParent
open Residual.PhaseClosure.ActualCanonicalParent (Data)

open DiskCovering.N27.Lower.Classification
noncomputable section

namespace Data
open Residual.PhaseClosure.ActualCanonicalParent.Data (A D ha hsize)
variable {R : ℝ} {C : ActualCompetitor R} (P : Data C)

/-- The original 825-word first-parent frontier, retaining exactly P.A. -/
theorem first_word_frontier (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.first) :
    ∃ t : Fin DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family.remaining.size,
      DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family.remaining[t.val] = P.A.f.index.val :=
  DiskCovering.N27.Lower.B16.PhaseClosure.B16PhysicalWordFrontier.in_joint_frontier P.A DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.family
    DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine.checked (P.D.size_eq_shell_card.trans h.2.1) (Or.inl rfl)
    (C.ownerCycle_count.trans h.1) P.hsize P.ha

/-- The original 5326-word second-parent frontier, retaining exactly P.A. -/
theorem second_word_frontier (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.second) :
    ∃ t : Fin DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family.remaining.size,
      DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family.remaining[t.val] = P.A.f.index.val :=
  DiskCovering.N27.Lower.B16.PhaseClosure.B16PhysicalWordFrontier.in_joint_frontier P.A DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.family
    DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen.checked (P.D.size_eq_shell_card.trans h.2.1) (Or.inr rfl)
    (C.ownerCycle_count.trans h.1) P.hsize P.ha

end Data


end
end DiskCovering.N27.Lower.B16.PhaseClosure.ActualCanonicalParent
end
