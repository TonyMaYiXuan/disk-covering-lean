module

public import DiskCovering.N27.Lower.PhaseClosure.ActualCanonicalPhysicalWord
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasTen

@[expose] public section

/-! The original B16 word reductions for a FIXED physical word binding.
Every source exclusion uses A.relabel, whose label field is explicitly the
canonical physical map. Neither the cyclic lift, canonical word nor owner
frame is reselected between inherited and joint-path exclusions. -/
namespace DiskCovering.N27.PhaseClosure.B16PhysicalWordFrontier

open Classification UnitDiskVoronoi ActualCanonicalPhysicalWord
open Classification.SupportRunOrder
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} {C : ActualCompetitor R}
  {D : CentralPatchBoundary.Data C.centers C.block}
  {L : ActualSupportLift C D} (A : Binding C D L)

theorem avoids_inherited (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) (i : Fin 5636) :
    (B16SupportPhaseBatchMaps.row i).word ≠ ActualCanonicalTarget.word C D A.f := by
  intro hword
  have r : FrameGraphTransport.Relabel (B16SupportPhaseBatchMaps.row i).target
      (ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount A.base) A.reverse := by
    change FrameGraphTransport.Relabel
      (CanonicalOII.graph 16 (B16SupportPhaseBatchMaps.row i).word) _ _ _
    rw [hword]
    exact A.relabel hcount hsize ha
  exact B16SupportPhaseBatchMaps.actual_excluded i (Fin.cast hcount A.base) A.reverse
    (ActualPhaseTarget.target C D hcount hsize) r
    (ActualPhaseTarget.realization C D hcount hsize)

theorem in_original_remaining (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) (hk : D.size=9 ∨ D.size=10) :
    ∃ j : Fin (B16SupportRemainingData.remaining D.size).size,
      (B16SupportRemainingData.remaining D.size)[j.val] = A.f.index.val := by
  let index : Fin (SupportWordData.table 16 D.size).size :=
    Fin.cast (congrArg (fun B => (SupportWordData.table B D.size).size) hcount) A.f.index
  have hw : ActualCanonicalTarget.word C D A.f =
      List.ofFn (SupportWordCensus.sourceWord 16 D.size index) :=
    B16ActualSupportReduction.source_word_cast hcount A.f.index
  rcases B16ActualSupportReduction.routes_complete hk index with ⟨j,hj⟩ | ⟨i,hi⟩
  · exact ⟨j,hj⟩
  · exact (avoids_inherited A hcount hsize ha i (hi.trans hw.symm)).elim

theorem in_joint_frontier {k : ℕ} (family : B16WordFarkasReduction.Family k)
    (hc : family.check=true) (hk : D.size=k) (hn : k=9 ∨ k=10)
    (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    ∃ t : Fin family.remaining.size, family.remaining[t.val] = A.f.index.val := by
  subst k
  obtain ⟨j,hj⟩ := in_original_remaining A hcount hsize ha hn
  let index : Fin (SupportWordData.table 16 D.size).size :=
    Fin.cast (congrArg (fun B => (SupportWordData.table B D.size).size) hcount) A.f.index
  have hw : ActualCanonicalTarget.word C D A.f =
      List.ofFn (SupportWordCensus.sourceWord 16 D.size index) :=
    B16ActualSupportReduction.source_word_cast hcount A.f.index
  rcases family.route_sound hc j index hj with ⟨t,ht⟩ | ⟨r,hr⟩
  · exact ⟨t,ht⟩
  · have mapping : FrameGraphTransport.Relabel (CanonicalOII.graph 16 (family.row r).word)
        (ActualPhaseTarget.target C D hcount hsize) (Fin.cast hcount A.base) A.reverse := by
      rw [hr,←hw]
      exact A.relabel hcount hsize ha
    exact ((family.row r).actual_excluded (family.rows_checked hc r)
      (Fin.cast hcount A.base) A.reverse (ActualPhaseTarget.target C D hcount hsize)
      mapping (ActualPhaseTarget.realization C D hcount hsize)).elim

/-- Same supplied L, all frame formulas and original OII bindings retained,
and the exact original 825-word frontier index is a conclusion. -/
theorem nine_of_lift (C : ActualCompetitor R)
    (D : CentralPatchBoundary.Data C.centers C.block) (L : ActualSupportLift C D)
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (hk : D.size=9) (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    ∃ A : Binding C D L, ∃ t : Fin B16WordFarkasNine.family.remaining.size,
      B16WordFarkasNine.family.remaining[t.val] = A.f.index.val := by
  obtain ⟨A⟩ := actual_binding_of_lift C D hp L
  exact ⟨A,in_joint_frontier A B16WordFarkasNine.family B16WordFarkasNine.checked
    hk (Or.inl rfl) hcount hsize ha⟩

/-- The identical fixed-map reduction for the other B16 parent. -/
theorem ten_of_lift (C : ActualCompetitor R)
    (D : CentralPatchBoundary.Data C.centers C.block) (L : ActualSupportLift C D)
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (hk : D.size=10) (hcount : C.ownerCycle.count=16)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27)
    (ha : C.outsideBlock.card=0) :
    ∃ A : Binding C D L, ∃ t : Fin B16WordFarkasTen.family.remaining.size,
      B16WordFarkasTen.family.remaining[t.val] = A.f.index.val := by
  obtain ⟨A⟩ := actual_binding_of_lift C D hp L
  exact ⟨A,in_joint_frontier A B16WordFarkasTen.family B16WordFarkasTen.checked
    hk (Or.inr rfl) hcount hsize ha⟩

/-- First parent, count-only entrance. The returned D and L are the ones
to use for every later central graph and actual outer sector. -/
theorem first_parent (C : ActualCompetitor R) (h : Goals.InParent C Goals.first) :
    ∃ (D : CentralPatchBoundary.Data C.centers C.block)
      (_hcount : C.ownerCycle.count=16)
      (_hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27),
      D.size=9 ∧ ∃ L : ActualSupportLift C D, ∃ A : Binding C D L,
        ∃ t : Fin B16WordFarkasNine.family.remaining.size,
          B16WordFarkasNine.family.remaining[t.val] = A.f.index.val := by
  have hB : C.owners.card=16 := h.1
  have hs : C.interfaceShell.card=9 := h.2.1
  have ha : C.outsideBlock.card=0 := h.2.2.2
  have h15 : 15 ≤ C.owners.card := by omega
  let D := C.boundary_of_fifteen_le h15
  have hk : D.size=9 := D.size_eq_shell_card.trans hs
  have hcount : C.ownerCycle.count=16 := C.ownerCycle_count.trans hB
  have hsize := ActualPhaseNetwork.four_parent_size C D Goals.first (Or.inl rfl) h
  have hp : SupportPatternBounds.Parent C.owners.card D.size := Or.inl ⟨hB,hk⟩
  obtain ⟨L⟩ := SupportRunOrder.actual_support_lift C D
    (C.all_deep_in_block_of_fifteen_le h15)
  exact ⟨D,hcount,hsize,hk,L,nine_of_lift C D L hp hk hcount hsize ha⟩

/-- Second parent with the identical retained physical interface. -/
theorem second_parent (C : ActualCompetitor R) (h : Goals.InParent C Goals.second) :
    ∃ (D : CentralPatchBoundary.Data C.centers C.block)
      (_hcount : C.ownerCycle.count=16)
      (_hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27),
      D.size=10 ∧ ∃ L : ActualSupportLift C D, ∃ A : Binding C D L,
        ∃ t : Fin B16WordFarkasTen.family.remaining.size,
          B16WordFarkasTen.family.remaining[t.val] = A.f.index.val := by
  have hB : C.owners.card=16 := h.1
  have hs : C.interfaceShell.card=10 := h.2.1
  have ha : C.outsideBlock.card=0 := h.2.2.2
  have h15 : 15 ≤ C.owners.card := by omega
  let D := C.boundary_of_fifteen_le h15
  have hk : D.size=10 := D.size_eq_shell_card.trans hs
  have hcount : C.ownerCycle.count=16 := C.ownerCycle_count.trans hB
  have hsize := ActualPhaseNetwork.four_parent_size C D Goals.second (Or.inr (Or.inl rfl)) h
  have hp : SupportPatternBounds.Parent C.owners.card D.size := Or.inr (Or.inl ⟨hB,hk⟩)
  obtain ⟨L⟩ := SupportRunOrder.actual_support_lift C D
    (C.all_deep_in_block_of_fifteen_le h15)
  exact ⟨D,hcount,hsize,hk,L,ten_of_lift C D L hp hk hcount hsize ha⟩








end
end DiskCovering.N27.PhaseClosure.B16PhysicalWordFrontier
