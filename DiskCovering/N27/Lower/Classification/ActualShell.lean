module

public import DiskCovering.N27.Lower.Classification.FullBoundary

@[expose] public section

/-!
The interface labels used in the autonomous-cover counts are exactly the
vertices of the complete actual simple block cycle.  Thus its length,
deep count, and original-label physical support assignment use one and the
same central object, not a radial replacement or an abstract shell list.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.Geometry.Basic (blend length length_le_of_sq_le sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

theorem blockFilling_constant_at_vertex {o : Fin C.siteCount}
    (hz : ∀ e : ActualEdge C.centers, o ∈ e.val → C.blockCycleChain e = 0) (f g : C.Face) (hof : o ∈ f.val) (hog : o ∈ g.val) :
    C.blockFillingCoeff f = C.blockFillingCoeff g := by
  have hshared {a : Fin C.siteCount} (hoa : o ≠ a) (f g : C.Face)
      (hof : o ∈ f.val) (haf : a ∈ f.val) (hog : o ∈ g.val) (hag : a ∈ g.val) :
      C.blockFillingCoeff f = C.blockFillingCoeff g := by
    let e := C.actualPairEdge o a (C.face_adjacency f hof haf hoa)
    exact C.blockFilling_eq_of_shared_zero_edge e f g
      ((f.linkTriangle_edge o a).mpr ⟨hoa,hof,haf⟩)
      ((g.linkTriangle_edge o a).mpr ⟨hoa,hog,hag⟩)
      (hz e (by simp [e,actualPairEdge]))
  let value : Fin C.siteCount → ZMod 2 := fun a =>
    if h : (actualLinkSkeleton C.centers).Adj o a then
      C.blockFillingCoeff (C.actualLink_edge_has_face o a h).choose else 0
  have hvalue (a : Fin C.siteCount) (h : C.Face)
      (hoa : o ≠ a) (hoh : o ∈ h.val) (hah : a ∈ h.val) :
      value a = C.blockFillingCoeff h := by
    have hadj : (actualLinkSkeleton C.centers).Adj o a := C.face_adjacency h hoh hah hoa
    simp only [value, dite_eq_left hadj]
    have hs := C.actualLink_chosen_face_members o a hadj
    exact hshared hoa _ h hs.1 hs.2 hoh hah
  have hstep {a b : Fin C.siteCount}
      (hab : (triangleLinkGraph (fun h : C.Face => h.linkTriangle) o).Adj a b) :
      value a = value b := by
    obtain ⟨_hab,hao,hbo,h,hoh,hah,hbh⟩ := hab
    rw [ActualFaceGeometry.Face.linkTriangle_vertices] at hoh hah hbh
    exact (hvalue a h hao.symm hoh hah).trans (hvalue b h hbo.symm hoh hbh).symm
  have hconstant {a b : Fin C.siteCount}
      (hreach : (triangleLinkGraph (fun h : C.Face => h.linkTriangle) o).Reachable a b) :
      value a = value b := by
    obtain ⟨walk⟩ := hreach
    induction walk with
    | nil => rfl
    | cons hedge walk ih => exact (hstep hedge).trans ih
  obtain ⟨a,haf,hao,_⟩ := face_exists_third_label f o o
  obtain ⟨b,hbg,hbo,_⟩ := face_exists_third_label g o o
  have hadj := C.face_adjacency f hof haf hao.symm
  have hbadj := C.face_adjacency g hog hbg hbo.symm
  have hab := C.actualLink_connected o a b hadj hbadj
  exact (hvalue a f hao.symm hof haf).symm.trans
    ((hconstant hab).trans (hvalue b g hbo.symm hog hbg))


def blockCycleVertices : Finset (Fin C.siteCount) :=
  Finset.univ.image C.boundaryCycleOfBlock.vertex

theorem chain_zero_at_vertex_off_cycle {v : Fin C.siteCount}
    (hv : v ∉ C.blockCycleVertices) (e : ActualEdge C.centers) (hve : v ∈ e.val) :
    C.blockCycleChain e = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hne : C.blockCycleEdge i ≠ e := by
    intro he
    have hmem : v ∈ (C.blockCycleEdge i).val := by simpa only [he] using hve
    change v ∈ s(C.boundaryCycleOfBlock.vertex i,
      C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)) at hmem
    rcases Sym2.mem_iff.mp hmem with hleft | hright
    · exact hv (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hleft.symm⟩)
    · exact hv (Finset.mem_image.mpr
        ⟨finRotate C.boundaryCycleOfBlock.length i,Finset.mem_univ _,hright.symm⟩)
  simp only [hne,ite_false]

/-- Exact identity between the autonomous-cover interface and the actual
simple shell cycle, on the original disk labels. -/
theorem interfaceShell_eq_cycle_vertices : C.interfaceShell = C.blockCycleVertices := by
  apply Finset.Subset.antisymm
  · intro v hv
    have hparts := Finset.mem_inter.mp hv
    have hvB : v ∈ C.block := hparts.1
    have hvShell := Finset.mem_filter.mp hparts.2
    obtain ⟨o,ho,hvo⟩ := hvShell.2
    by_contra hnot
    have hzero := C.chain_zero_at_vertex_off_cycle hnot
    obtain ⟨f,hf,hvf⟩ := C.block_vertex_has_face v hvB
    obtain ⟨g,hvg,hog⟩ := C.actualLink_edge_has_face v o hvo
    simp only [ActualFaceGeometry.Face.linkTriangle_vertices] at hvg hog
    have hsame := C.blockFilling_constant_at_vertex hzero f g hvf hvg
    rw [C.blockFillingCoeff_one_on_blockFaces f hf,
      C.blockFilling_zero_of_owner g ho hog] at hsame
    exact one_ne_zero hsame
  · intro v hv
    obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp hv
    exact (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)).1

theorem interfaceShell_card_eq_cycle_length :
    C.interfaceShell.card = C.boundaryCycleOfBlock.length := by
  rw [C.interfaceShell_eq_cycle_vertices]
  simp only [blockCycleVertices,Finset.card_image_of_injective _
    C.boundaryCycleOfBlock.vertex_injective,Finset.card_univ,Fintype.card_fin]

theorem actualShell_length_ge_eight : 8 ≤ C.boundaryCycleOfBlock.length := by
  rw [← C.interfaceShell_card_eq_cycle_length]
  exact C.interfaceShell_ge_eight

theorem actualShell_exact (v : Fin C.siteCount) :
    v ∈ C.interfaceShell ↔ ∃ i, C.boundaryCycleOfBlock.vertex i = v := by
  rw [C.interfaceShell_eq_cycle_vertices]
  simp [blockCycleVertices]

theorem actualShell_deep_partition :
    C.boundaryCycleOfBlock.length + C.blockDeep.card = C.block.card := by
  rw [← C.interfaceShell_card_eq_cycle_length]
  exact C.interfaceShell_add_deep

theorem actualShell_four_part_budget :
    C.owners.card + C.boundaryCycleOfBlock.length + C.blockDeep.card + C.outsideBlock.card ≤ 27 := by
  rw [← C.interfaceShell_card_eq_cycle_length]
  exact C.actual_four_part_budget

theorem actualShell_segments_far (i : Fin C.boundaryCycleOfBlock.length)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    upperRadius < length (blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
      (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i)))) :=
  C.blockBoundary_edge_far (C.boundaryCycleOfBlock.edge_mem i) ht0 ht1

theorem fullBlock_origin_center_near : length (C.centers C.originLabel) ≤ C.coveringRadius := by
  apply length_le_of_sq_le C.radius_nonneg
  have h := cell_distance_le C.prepared.cover C.originLabel_cell
  simpa [sqDist,sqNorm] using h

theorem originLabel_not_shell : C.originLabel ∉ C.interfaceShell := by
  intro h
  exact (Finset.mem_sdiff.mp C.originLabel_deep).2 (Finset.mem_inter.mp h).2

theorem originLabel_not_cycle : C.originLabel ∉ C.blockCycleVertices := by
  rw [← C.interfaceShell_eq_cycle_vertices]
  exact C.originLabel_not_shell




end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
