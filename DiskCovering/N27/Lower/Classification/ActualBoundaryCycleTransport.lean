module

public import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram
public import DiskCovering.N27.Lower.Classification.ShellChordFilling
public import DiskCovering.N27.Lower.Classification.ShellCycleCoordinates

@[expose] public section

/-! The two complete actual shell constructions have one identical
directed edge family.  Their chosen starting labels may differ, so this
module constructs the physical-label equivalence and proves that it
commutes with successor.  An `ActualBoundaryDiagram` then composes its
single shell relabeling with that equivalence. -/
namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi ActualFaceGeometry VoronoiFaceOrientation
open FiniteDirectedCycles CentralPatchBoundary
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem face_positiveEdges_eq_directed (f : C.Face) :
    f.positiveEdges=directedEdges (positiveTriangle f) := by
  unfold VoronoiFace.positiveEdges VoronoiFace.positiveSecond VoronoiFace.positiveThird
    positiveTriangle VoronoiFace.originalOrientation orient
  split_ifs <;> rfl

theorem blockBoundary_eq_rim : C.blockBoundary=rim C.centers C.block := by
  have hfaces : C.blockFaces=CentralPatchBoundary.faces C.centers C.block := rfl
  unfold blockBoundary ActualFaceGeometry.actualDirectedBoundary
    ActualFaceGeometry.actualDirectedEdges rim
    FiniteBoundaryIntegral.boundaryEdges FiniteBoundaryIntegral.allEdges
  rw [hfaces]
  have he : (ActualFaceGeometry.Face.positiveEdges (centers := C.centers)) =
      (fun f : C.Face => directedEdges (positiveTriangle f)) := by
    funext f
    unfold ActualFaceGeometry.Face.positiveEdges ActualFaceGeometry.Face.positiveSecond
      ActualFaceGeometry.Face.positiveThird positiveTriangle
      ActualFaceGeometry.Face.originalOrientation orient
    split_ifs <;> rfl
  rw [he]

def boundaryBlockIndex (D : Data C.centers C.block) (i : Fin D.size) :
    Fin C.boundaryCycleOfBlock.length := by
  have hi : D.vertex i∈C.interfaceShell := D.vertex_mem i
  rw [C.interfaceShell_eq_cycle_vertices] at hi
  exact (Finset.mem_image.mp hi).choose

theorem boundaryBlockIndex_binding (D : Data C.centers C.block) (i : Fin D.size) :
    C.boundaryCycleOfBlock.vertex (C.boundaryBlockIndex D i)=D.vertex i := by
  exact (Finset.mem_image.mp (show D.vertex i∈
    Finset.univ.image C.boundaryCycleOfBlock.vertex by
      change D.vertex i ∈ C.blockCycleVertices
      rw [← C.interfaceShell_eq_cycle_vertices]
      exact D.vertex_mem i)).choose_spec.2

theorem boundaryBlockIndex_injective (D : Data C.centers C.block) :
    Function.Injective (C.boundaryBlockIndex D) := by
  intro i j hij
  apply D.vertex.injective
  rw [← C.boundaryBlockIndex_binding D i,← C.boundaryBlockIndex_binding D j,hij]

theorem boundaryBlockIndex_surjective (D : Data C.centers C.block) :
    Function.Surjective (C.boundaryBlockIndex D) := by
  intro j
  have hj : C.boundaryCycleOfBlock.vertex j∈C.interfaceShell :=
    (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem j)).1
  change C.boundaryCycleOfBlock.vertex j ∈ C.block ∩ CentralBarrier.shellSites C.centers at hj
  rw [← D.vertex_image] at hj
  obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
  refine ⟨i,C.boundaryCycleOfBlock.vertex_injective ?_⟩
  rw [C.boundaryBlockIndex_binding D i,hij]

def boundaryBlockEquiv (D : Data C.centers C.block) :
    Fin D.size ≃ Fin C.boundaryCycleOfBlock.length :=
  Equiv.ofBijective (C.boundaryBlockIndex D)
    ⟨C.boundaryBlockIndex_injective D,C.boundaryBlockIndex_surjective D⟩

theorem boundaryBlockEquiv_binding (D : Data C.centers C.block) (i : Fin D.size) :
    C.boundaryCycleOfBlock.vertex (C.boundaryBlockEquiv D i)=D.vertex i :=
  C.boundaryBlockIndex_binding D i

theorem boundaryBlockEquiv_next (D : Data C.centers C.block) (i : Fin D.size) :
    C.boundaryBlockEquiv D (finRotate D.size i)=
      finRotate C.boundaryCycleOfBlock.length (C.boundaryBlockEquiv D i) := by
  have he : (D.vertex i,D.vertex (finRotate D.size i))∈C.blockBoundary := by
    rw [C.blockBoundary_eq_rim,D.rim_complete]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [C.blockBoundary_eq_cycle_edges] at he
  obtain ⟨j,hj,hpair⟩ := Finset.mem_image.mp he
  have hfirst : j=C.boundaryBlockEquiv D i := by
    apply C.boundaryCycleOfBlock.vertex_injective
    exact (congrArg Prod.fst hpair).trans (C.boundaryBlockEquiv_binding D i).symm
  apply C.boundaryCycleOfBlock.vertex_injective
  rw [C.boundaryBlockEquiv_binding D (finRotate D.size i),← hfirst]
  exact (congrArg Prod.snd hpair).symm

theorem boundaryBlock_outsideFace (D : Data C.centers C.block) (i : Fin D.size) :
    C.cycleSupportFace (C.boundaryBlockEquiv D i)=D.outsideFace i := by
  let j := C.boundaryBlockEquiv D i
  let a := C.boundaryCycleOfBlock.vertex j
  let b := C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length j)
  have ha : a=D.vertex i := C.boundaryBlockEquiv_binding D i
  have hb : b=D.vertex (finRotate D.size i) := by
    change C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length
      (C.boundaryBlockEquiv D i))=D.vertex (finRotate D.size i)
    rw [← C.boundaryBlockEquiv_next D i]
    exact C.boundaryBlockEquiv_binding D _
  have hne : a≠b := (C.blockBoundary_adjacent (C.boundaryCycleOfBlock.edge_mem j)).1
  have hinside : a∈(D.insideFace i).val ∧ b∈(D.insideFace i).val := by
    obtain ⟨_,_,hi,hj,_⟩ := directed_edge_owners C.prepared.normalizedCover
      (D.insideFace i) (D.inside_edge i)
    exact ⟨by simpa only [ha] using hi,by simpa only [hb] using hj⟩
  have houtside : a∈(D.outsideFace i).val ∧ b∈(D.outsideFace i).val := by
    rw [D.outside_vertices,ha,hb]
    simp
  have hinB : D.insideFace i∈C.blockFaces := (C.mem_blockFaces _).mpr (D.inside_subset i)
  have houtB : D.outsideFace i∉C.blockFaces := C.owner_face_not_blockFaces _
    (D.support_outer i) (by rw [D.outside_vertices]; simp)
  have hio : D.insideFace i≠D.outsideFace i := fun he => houtB (he ▸ hinB)
  have hpair := C.actualEdge_faces_eq_pair (C.blockCycleEdge j)
    (D.insideFace i) (D.outsideFace i) hio
    (((D.insideFace i).linkTriangle_edge a b).mpr ⟨hne,hinside⟩)
    (((D.outsideFace i).linkTriangle_edge a b).mpr ⟨hne,houtside⟩)
  have hs := C.cycleSupport_spec j
  have hmem : C.cycleSupportFace j∈({D.insideFace i,D.outsideFace i} : Finset C.Face) := by
    rw [← hpair]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((C.cycleSupportFace j).linkTriangle_edge a b).mpr ⟨hne,hs.1,hs.2.1⟩⟩
  have hnB := C.owner_face_not_blockFaces (C.cycleSupportFace j) hs.2.2.2.2 hs.2.2.1
  rcases Finset.mem_insert.mp hmem with he | he
  · exact False.elim (hnB (he.symm ▸ hinB))
  · exact Finset.mem_singleton.mp he

theorem boundaryBlock_support_label (D : Data C.centers C.block) (i : Fin D.size) :
    C.cycleSupportLabel (C.boundaryBlockEquiv D i)=D.support i := by
  let j := C.boundaryBlockEquiv D i
  have hs := C.cycleSupport_spec j
  have hmem := hs.2.2.1
  rw [C.boundaryBlock_outsideFace D i,D.outside_vertices] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with he | he | he
  · exact False.elim (hs.2.2.2.1 (by
      simpa only [he] using (Finset.mem_inter.mp (D.vertex_mem i)).1))
  · exact False.elim (hs.2.2.2.1 (by
      simpa only [he] using (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size i))).1))
  · exact he

theorem boundaryBlock_support_owner (D : Data C.centers C.block) (i : Fin D.size) :
    C.cycleSupportOwner (C.boundaryBlockEquiv D i)=C.edgeOwner D i := by
  apply C.ownerEnumeration_injective
  rw [C.cycleSupportOwner_label,C.boundaryBlock_support_label]
  exact (C.boundarySupportOwner_label D i).symm

theorem cycleSupportOwner_injective_of_boundary (D : Data C.centers C.block)
    (hinj : Function.Injective (C.edgeOwner D)) : Function.Injective C.cycleSupportOwner := by
  intro i j hij
  obtain ⟨a,rfl⟩ := (C.boundaryBlockEquiv D).surjective i
  obtain ⟨b,rfl⟩ := (C.boundaryBlockEquiv D).surjective j
  rw [C.boundaryBlock_support_owner,C.boundaryBlock_support_owner] at hij
  exact congrArg (C.boundaryBlockEquiv D) (hinj hij)

theorem cycleSupportOwner_injective_of_labels {b k : ℕ}
    (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (hinj : Function.Injective (BoundaryLabels.support C hB hk)) :
    Function.Injective C.cycleSupportOwner := by
  apply C.cycleSupportOwner_injective_of_boundary C.actualBoundary
  exact (SupportAccounting.reindex_injective_iff (C.edgeOwner C.actualBoundary)
    (BoundaryLabels.shellEquiv C hk) (BoundaryLabels.ownerEquiv C hB)).mp hinj

end
end DiskCovering.N27.Classification.ActualCompetitor

namespace DiskCovering.N27.Classification.ActualBoundaryDiagram
open UnitDiskVoronoi ActualFaceGeometry ShellCycleCoordinates
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

def blockIndex : Fin k ≃ Fin C.boundaryCycleOfBlock.length :=
  D.relabel.shell.trans ((BoundaryLabels.shellEquiv C D.shell_count).trans
    (C.boundaryBlockEquiv C.actualBoundary))

theorem blockIndex_binding (j : Fin k) :
    C.boundaryCycleOfBlock.vertex (D.blockIndex j)=D.shell j := by
  simpa only [blockIndex,Equiv.trans_apply,ActualBoundaryDiagram.shell,
    BoundaryLabels.center_shell] using
    C.boundaryBlockEquiv_binding C.actualBoundary
      (BoundaryLabels.shellEquiv C D.shell_count (D.relabel.shell j))

theorem blockIndex_steps (j : Fin k) :
    D.blockIndex (finRotate k j)=
        finRotate C.boundaryCycleOfBlock.length (D.blockIndex j) ∨
      D.blockIndex j=finRotate C.boundaryCycleOfBlock.length
        (D.blockIndex (finRotate k j)) := by
  rcases D.relabel.shell_edge j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left
    change C.boundaryBlockEquiv C.actualBoundary
        (BoundaryLabels.shellEquiv C D.shell_count (D.relabel.shell (finRotate k j)))=_
    rw [hb,BoundaryLabels.shellEquiv_rotate,C.boundaryBlockEquiv_next]
    rw [← ha]
    rfl
  · right
    change C.boundaryBlockEquiv C.actualBoundary
        (BoundaryLabels.shellEquiv C D.shell_count (D.relabel.shell j))=_
    rw [ha,BoundaryLabels.shellEquiv_rotate,C.boundaryBlockEquiv_next]
    rw [← hb]
    rfl

theorem blockIndex_length (D : ActualBoundaryDiagram C u) :
    k=C.boundaryCycleOfBlock.length := by
  simpa only [Fintype.card_fin] using Fintype.card_congr D.blockIndex

private theorem cycle_size_le_twelve : C.boundaryCycleOfBlock.length≤12 := by
  rw [← Fintype.card_fin C.boundaryCycleOfBlock.length,
    ← Fintype.card_congr (C.boundaryBlockEquiv C.actualBoundary),Fintype.card_fin]
  exact ShellChordFilling.shell_size_le_twelve C C.actualBoundary

private theorem cycle_size_ge_three : 3≤C.boundaryCycleOfBlock.length := by
  rw [← Fintype.card_fin C.boundaryCycleOfBlock.length,
    ← Fintype.card_congr (C.boundaryBlockEquiv C.actualBoundary),Fintype.card_fin]
  exact C.actualBoundary.size_ge_three

theorem crossing_across (a b c d : Fin k) (h : Exact.TwoDeepGraph.Crossing a b c d) :
    Across (D.blockIndex a) (D.blockIndex b) (D.blockIndex c) (D.blockIndex d) :=
  across_of_crossing_equiv (cycle_size_le_twelve (C := C)) (cycle_size_ge_three (C := C))
    D.blockIndex_length D.blockIndex D.blockIndex_steps a b c d h

private def shellEquiv : Fin k ≃ Fin C.actualBoundary.size :=
  D.relabel.shell.trans (BoundaryLabels.shellEquiv C D.shell_count)

private theorem shellEquiv_binding (j : Fin k) :
    C.actualBoundary.vertex (shellEquiv D j)=D.shell j := by
  rw [ActualBoundaryDiagram.shell,BoundaryLabels.center_shell]
  rfl

private theorem shellEquiv_steps (j : Fin k) :
    shellEquiv D (finRotate k j)=finRotate C.actualBoundary.size (shellEquiv D j) ∨
      shellEquiv D j=finRotate C.actualBoundary.size (shellEquiv D (finRotate k j)) := by
  rcases D.relabel.shell_edge j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left
    simp only [shellEquiv,Equiv.trans_apply,hb,BoundaryLabels.shellEquiv_rotate,← ha]
  · right
    simp only [shellEquiv,Equiv.trans_apply,ha,BoundaryLabels.shellEquiv_rotate,← hb]

private theorem shellEquiv_length (D : ActualBoundaryDiagram C u) :
    k=C.actualBoundary.size := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (shellEquiv D)

/-- Strictly interleaved original shell chords are incompatible, in the
exact labels and possible reflected order of this actual diagram. -/
theorem no_interleaving_shell_chords (a b c d : Fin k)
    (hcross : Exact.TwoDeepGraph.Crossing a b c d)
    (hab : VoronoiAdjacent C.centers (D.shell a) (D.shell b)) :
    ¬VoronoiAdjacent C.centers (D.shell c) (D.shell d) := by
  let start := shellEquiv D a
  let length := ShellArcData.endpoint start (shellEquiv D b)
  have hend : ShellArcData.point start length.val=shellEquiv D b :=
    ShellArcData.endpoint_point (ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
      C.actualBoundary.size_ge_three start (shellEquiv D b)
  have chord : VoronoiAdjacent C.centers
      (ShellChordFilling.site C.actualBoundary start 0)
      (ShellChordFilling.site C.actualBoundary start length.val) := by
    simpa only [ShellChordFilling.site,ShellArcData.point_zero,hend,
      start,shellEquiv_binding D] using hab
  have hc := across_of_crossing_equiv (ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three (shellEquiv_length D) (shellEquiv D)
    (shellEquiv_steps D) a b c d hcross
  intro hcd
  rcases hc.2.2.2.2 with hforward | hbackward
  · apply ShellChordFilling.no_interleaving_chord C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D c) (shellEquiv D d) chord hforward.1 hforward.2 hc.2.2.1
      (by simpa only [hend] using hc.2.2.2.1)
    simpa only [shellEquiv_binding D] using hcd
  · have hdc : VoronoiAdjacent C.centers (D.shell d) (D.shell c) :=
      voronoiDualGraph_symmetric C.centers hcd
    apply ShellChordFilling.no_interleaving_chord C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D d) (shellEquiv D c) chord hbackward.1 hbackward.2 hc.1
      (by simpa only [hend] using hc.2.1)
    simpa only [shellEquiv_binding D] using hdc

/-- A fixed actual deep label cannot have neighbors on both sides of
the same actual shell chord.  No condition on the number of deep labels
or outside attachments occurs in this theorem. -/
theorem no_deep_split (a b c d : Fin k)
    (hcross : Exact.TwoDeepGraph.Crossing a b c d)
    (hab : VoronoiAdjacent C.centers (D.shell a) (D.shell b))
    {x : Fin C.siteCount} (hx : x∈C.blockDeep)
    (hxc : VoronoiAdjacent C.centers x (D.shell c))
    (hxd : VoronoiAdjacent C.centers x (D.shell d)) : False := by
  let start := shellEquiv D a
  let length := ShellArcData.endpoint start (shellEquiv D b)
  have hend : ShellArcData.point start length.val=shellEquiv D b :=
    ShellArcData.endpoint_point (ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
      C.actualBoundary.size_ge_three start (shellEquiv D b)
  have chord : VoronoiAdjacent C.centers
      (ShellChordFilling.site C.actualBoundary start 0)
      (ShellChordFilling.site C.actualBoundary start length.val) := by
    simpa only [ShellChordFilling.site,ShellArcData.point_zero,hend,
      start,shellEquiv_binding D] using hab
  have hc := across_of_crossing_equiv (ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three (shellEquiv_length D) (shellEquiv D)
    (shellEquiv_steps D) a b c d hcross
  rcases hc.2.2.2.2 with hforward | hbackward
  · apply ShellChordFilling.no_deep_neighbors_both_sides C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D c) (shellEquiv D d) chord hx hforward.1 hforward.2 hc.2.2.1
      (by simpa only [hend] using hc.2.2.2.1)
    · simpa only [shellEquiv_binding D] using hxc
    · simpa only [shellEquiv_binding D] using hxd
  · apply ShellChordFilling.no_deep_neighbors_both_sides C C.actualBoundary C.all_deep_in_block
      start length (shellEquiv D d) (shellEquiv D c) chord hx hbackward.1 hbackward.2 hc.1
      (by simpa only [hend] using hc.2.1)
    · simpa only [shellEquiv_binding D] using hxd
    · simpa only [shellEquiv_binding D] using hxc


end
end DiskCovering.N27.Classification.ActualBoundaryDiagram
