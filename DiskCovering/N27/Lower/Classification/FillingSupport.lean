module

public import DiskCovering.N27.Lower.Classification.OwnerLinks

@[expose] public section

/-!
Support of the actual F₂ filling of the selected central simple cycle.

The coefficients refer to the complete original face set.  An edge through
an actual boundary owner cannot be an edge of the central cycle, since
both ends of that cycle lie in the original nonowner block.  The actual
one-or-two-face incidence equations and the connected owner stars then
force every owner-containing face to have coefficient zero.
-/

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi ActualFaceGeometry FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def actualPairEdge (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) : ActualEdge C.centers :=
  ⟨s(i,j), by simpa only [SimpleGraph.mem_edgeSet] using hadj⟩

theorem actualLink_chosen_face_members (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) :
    let f := (C.actualLink_edge_has_face i j hadj).choose
    i ∈ f.val ∧ j ∈ f.val := by
  let f := (C.actualLink_edge_has_face i j hadj).choose
  change i ∈ f.val ∧ j ∈ f.val
  rw [← VoronoiFace.linkTriangle_vertices f]
  exact (C.actualLink_edge_has_face i j hadj).choose_spec

def blockFillingCoeff : C.Face → ZMod 2 :=
  C.blockCycle_unique_actual_filling.choose

theorem blockFillingCoeff_spec :
    (∑ f, C.blockFillingCoeff f • actualEdgeFaceBoundary f) = C.blockCycleChain :=
  C.blockCycle_unique_actual_filling.choose_spec.1

def blockFillingFaces : Finset C.Face :=
  Finset.univ.filter (fun f => C.blockFillingCoeff f ≠ 0)

/-- The same global filling equation evaluated on one original edge. -/
theorem blockFilling_edge_equation (e : ActualEdge C.centers) :
    (∑ f ∈ Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges),
      C.blockFillingCoeff f) = C.blockCycleChain e := by
  have he := congrFun C.blockFillingCoeff_spec e
  simpa only [Finset.sum_apply, Pi.smul_apply, actualEdgeFaceBoundary,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_filter] using he

theorem actualEdge_face_card_le_two (e : ActualEdge C.centers) :
    (Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges)).card ≤ 2 := by
  rw [← actualEdge_endpoints e,
    actualLink_pair_faces_card C.centers (actualEdgeSrc e) (actualEdgeDst e)
      (actualEdge_ne e)]
  exact voronoiPairFaces_card_le_two C.centers
    C.prepared.general_position.injective C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three
    (actualEdge_ne e)

/-- A non-cycle edge shared by two original faces transports their
coefficients without changing them.  This uses the complete incidence
bound; it does not discard a possible third face by assumption. -/
theorem blockFilling_eq_of_shared_zero_edge (e : ActualEdge C.centers)
    (f g : C.Face) (hf : e.val ∈ f.linkTriangle.edges)
    (hg : e.val ∈ g.linkTriangle.edges) (hz : C.blockCycleChain e = 0) :
    C.blockFillingCoeff f = C.blockFillingCoeff g := by
  by_cases hfg : f = g
  · simp only [hfg]
  let S := Finset.univ.filter (fun h : C.Face => e.val ∈ h.linkTriangle.edges)
  have hsub : ({f,g} : Finset C.Face) ⊆ S := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hset : S = {f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_insert_of_notMem (by simpa using hfg), Finset.card_singleton]
    exact C.actualEdge_face_card_le_two e
  have he := C.blockFilling_edge_equation e
  change (∑ h ∈ S, C.blockFillingCoeff h) = C.blockCycleChain e at he
  rw [hset,hz] at he
  have he' : C.blockFillingCoeff f + C.blockFillingCoeff g = 0 := by
    simpa [hfg] using he
  have hh := eq_neg_of_add_eq_zero_left he'
  simpa only [ZMod.neg_eq_self_mod_two] using hh

theorem blockCycleEdge_endpoints_nonowners (i : Fin C.boundaryCycleOfBlock.length)
    {v : Fin C.siteCount} (hv : v ∈ (C.blockCycleEdge i).val) :
    v ∈ C.nonowners := by
  have hblock := C.blockBoundary_internal_face (C.boundaryCycleOfBlock.edge_mem i)
  change v ∈ s(C.boundaryCycleOfBlock.vertex i,
    C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)) at hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact C.block_subset_nonowners hblock.2.1
  · exact C.block_subset_nonowners hblock.2.2.1

/-- Every original edge through a real owner has zero central-cycle value. -/
theorem ownerEdge_chain_zero (e : ActualEdge C.centers) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hoe : o ∈ e.val) : C.blockCycleChain e = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hne : C.blockCycleEdge i ≠ e := by
    intro heq
    have hm : o ∈ (C.blockCycleEdge i).val := by simpa only [heq] using hoe
    have hn := C.blockCycleEdge_endpoints_nonowners i hm
    exact (TwoLayerBoundaryCount.mem_interiorSites.mp hn) ho
  simp only [hne, ite_false]

theorem blockFilling_eq_of_shared_owner_edge {o a : Fin C.siteCount}
    (ho : o ∈ C.owners) (hoa : o ≠ a) (f g : C.Face)
    (hof : o ∈ f.val) (haf : a ∈ f.val) (hog : o ∈ g.val) (hag : a ∈ g.val) :
    C.blockFillingCoeff f = C.blockFillingCoeff g := by
  let e := C.actualPairEdge o a (C.face_adjacency f hof haf hoa)
  apply C.blockFilling_eq_of_shared_zero_edge e f g
  · exact (f.linkTriangle_edge o a).mpr ⟨hoa,hof,haf⟩
  · exact (g.linkTriangle_edge o a).mpr ⟨hoa,hog,hag⟩
  · exact C.ownerEdge_chain_zero e ho (by simp [e,actualPairEdge])

/-- All original faces through a fixed true owner have the same filling
coefficient.  Connectivity here is the proven physical neighbor link. -/
theorem blockFilling_constant_on_owner_faces {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (f g : C.Face) (hof : o ∈ f.val) (hog : o ∈ g.val) :
    C.blockFillingCoeff f = C.blockFillingCoeff g := by
  let value : Fin C.siteCount → ZMod 2 := fun a =>
    if h : (actualLinkSkeleton C.centers).Adj o a then
      C.blockFillingCoeff (C.actualLink_edge_has_face o a h).choose else 0
  have hvalue (a : Fin C.siteCount) (h : C.Face)
      (hoa : o ≠ a) (hoh : o ∈ h.val) (hah : a ∈ h.val) :
      value a = C.blockFillingCoeff h := by
    have hadj : (actualLinkSkeleton C.centers).Adj o a := C.face_adjacency h hoh hah hoa
    simp only [value, dite_eq_left hadj]
    have hs := C.actualLink_chosen_face_members o a hadj
    exact C.blockFilling_eq_of_shared_owner_edge ho hoa _ h hs.1 hs.2 hoh hah
  have hstep {a b : Fin C.siteCount}
      (hab : (triangleLinkGraph (fun h : C.Face => h.linkTriangle) o).Adj a b) :
      value a = value b := by
    obtain ⟨_hab,hao,hbo,h,hoh,hah,hbh⟩ := hab
    rw [Face.linkTriangle_vertices] at hoh hah hbh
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

theorem blockFilling_boundaryFace_zero (i : Fin C.ownerCycle.count) :
    C.blockFillingCoeff (C.actualLink_boundaryFace i) = 0 := by
  let e := C.actualPairEdge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i)) (C.ownerCycle_step_adjacent i)
  have hset : Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges) =
      {C.actualLink_boundaryFace i} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact (C.actualLink_boundary_face_unique i).choose_spec.2 f
    · rintro rfl
      exact C.actualLink_boundaryFace_incident i
  have he := C.blockFilling_edge_equation e
  rw [hset] at he
  have hz := C.ownerEdge_chain_zero e (C.ownerCycle.owner_boundary i)
    (by simp [e,actualPairEdge])
  simpa only [Finset.sum_singleton,hz] using he

/-- No face of the actual F₂ filling contains a true boundary owner. -/
theorem blockFilling_zero_of_owner (f : C.Face) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hof : o ∈ f.val) : C.blockFillingCoeff f = 0 := by
  obtain ⟨i,hi⟩ := (C.ownerCycle_exact o).mp ho
  let g := C.actualLink_boundaryFace i
  have hp := (g.linkTriangle_edge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i))).mp (C.actualLink_boundaryFace_incident i)
  have hog : o ∈ g.val := hi ▸ hp.2.1
  exact (C.blockFilling_constant_on_owner_faces ho f g hof hog).trans
    (C.blockFilling_boundaryFace_zero i)

theorem blockFillingFaces_nonowners {f : C.Face} (hf : f ∈ C.blockFillingFaces) :
    f.val ⊆ C.nonowners := by
  intro o hof
  apply TwoLayerBoundaryCount.mem_interiorSites.mpr
  intro ho
  exact (Finset.mem_filter.mp hf).2 (C.blockFilling_zero_of_owner f ho hof)

theorem actualEdge_faces_eq_pair (e : ActualEdge C.centers)
    (f g : C.Face) (hfg : f ≠ g)
    (hf : e.val ∈ f.linkTriangle.edges) (hg : e.val ∈ g.linkTriangle.edges) :
    Finset.univ.filter (fun h : C.Face => e.val ∈ h.linkTriangle.edges) = {f,g} := by
  have hsub : ({f,g} : Finset C.Face) ⊆
      Finset.univ.filter (fun h : C.Face => e.val ∈ h.linkTriangle.edges) := by
    intro h hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  simpa [hfg] using C.actualEdge_face_card_le_two e

/-- A filling face on a selected cycle edge is the genuine inner block
face: the other actual face contains an owner and has coefficient zero. -/
theorem blockFilling_face_of_cycleEdge (i : Fin C.boundaryCycleOfBlock.length)
    (f : C.Face) (hf : f ∈ C.blockFillingFaces)
    (he : (C.blockCycleEdge i).val ∈ f.linkTriangle.edges) : f ∈ C.blockFaces := by
  let a := C.boundaryCycleOfBlock.vertex i
  let b := C.boundaryCycleOfBlock.vertex
    (finRotate C.boundaryCycleOfBlock.length i)
  obtain ⟨hab,_ha,_hb,g,hgB,hge⟩ :=
    C.blockBoundary_internal_face (C.boundaryCycleOfBlock.edge_mem i)
  have hgp := (g.positive_edge_iff_pair (a,b) hab).mp (Or.inl hge)
  have hgedge : (C.blockCycleEdge i).val ∈ g.linkTriangle.edges :=
    (g.linkTriangle_edge a b).mpr ⟨hab,hgp.1,hgp.2⟩
  obtain ⟨h,o,hah,hbh,hoh,hoout,ho⟩ :=
    C.blockBoundary_external_face (C.boundaryCycleOfBlock.edge_mem i)
  have hhedge : (C.blockCycleEdge i).val ∈ h.linkTriangle.edges :=
    (h.linkTriangle_edge a b).mpr ⟨hab,hah,hbh⟩
  have hgh : g ≠ h := by
    intro heq
    exact hoout ((C.mem_blockFaces g).mp hgB (heq.symm ▸ hoh))
  have hpair := C.actualEdge_faces_eq_pair (C.blockCycleEdge i) g h hgh hgedge hhedge
  have hmem : f ∈ ({g,h} : Finset C.Face) := by
    rw [← hpair]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact hgB
  · exact False.elim ((Finset.mem_filter.mp hf).2 (C.blockFilling_zero_of_owner f ho hoh))

/-- A filled nonowner face across a block edge stays in the same original
block, by its two distinct block neighbors. -/
theorem blockFilling_face_closed_across_edge (e : ActualEdge C.centers)
    (f g : C.Face) (hf : f ∈ C.blockFillingFaces) (hg : g ∈ C.blockFaces)
    (hfe : e.val ∈ f.linkTriangle.edges) (hge : e.val ∈ g.linkTriangle.edges) :
    f ∈ C.blockFaces := by
  have hfi : actualEdgeSrc e ∈ f.val := by
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem hfe
      ((actualEdge_mem e (actualEdgeSrc e)).mp (Or.inl rfl))
  have hfj : actualEdgeDst e ∈ f.val := by
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem hfe
      ((actualEdge_mem e (actualEdgeDst e)).mp (Or.inr rfl))
  have hgi : actualEdgeSrc e ∈ g.val := by
    rw [← g.linkTriangle_vertices]
    exact g.linkTriangle.edge_endpoint_mem hge
      ((actualEdge_mem e (actualEdgeSrc e)).mp (Or.inl rfl))
  have hgj : actualEdgeDst e ∈ g.val := by
    rw [← g.linkTriangle_vertices]
    exact g.linkTriangle.edge_endpoint_mem hge
      ((actualEdge_mem e (actualEdgeDst e)).mp (Or.inr rfl))
  have hiB := (C.mem_blockFaces g).mp hg hgi
  have hjB := (C.mem_blockFaces g).mp hg hgj
  apply (C.mem_blockFaces f).mpr
  intro k hk
  by_cases hki : k = actualEdgeSrc e
  · simpa only [hki] using hiB
  by_cases hkj : k = actualEdgeDst e
  · simpa only [hkj] using hjB
  exact C.block_closed_under_two_neighbors hiB hjB (actualEdge_ne e)
    (C.blockFillingFaces_nonowners hf hk)
    (C.face_adjacency f hk hfi hki) (C.face_adjacency f hk hfj hkj)

/-- The unique actual filling uses only actual faces of the original
central block.  Free-edge elimination is applied to the putative bad
filled faces; its free edge cannot be a cycle edge, and every other face
on it has zero coefficient.  Its own nonzero coefficient then contradicts
the original F₂ edge equation. -/
theorem blockFillingFaces_subset_blockFaces : C.blockFillingFaces ⊆ C.blockFaces := by
  classical
  intro target htarget
  by_contra htargetB
  let bad := C.blockFillingFaces.filter (fun f => f ∉ C.blockFaces)
  have hbad : bad.Nonempty := ⟨target,Finset.mem_filter.mpr ⟨htarget,htargetB⟩⟩
  obtain ⟨pair,hcard⟩ := actualLink_faces_free C.prepared.general_position.injective
    C.prepared.general_position.no_three C.prepared.general_position.no_four
    C.prepared.general_position.no_boundary_three bad hbad
  obtain ⟨f,hfset⟩ := Finset.card_eq_one.mp hcard
  have hfmem : f ∈ bad.filter (fun g => pair ∈ g.linkTriangle.edges) := by
    rw [hfset]
    exact Finset.mem_singleton_self _
  have hfbad := (Finset.mem_filter.mp hfmem).1
  have hfe := (Finset.mem_filter.mp hfmem).2
  have hfFill : f ∈ C.blockFillingFaces := (Finset.mem_filter.mp hfbad).1
  have hfNot : f ∉ C.blockFaces := (Finset.mem_filter.mp hfbad).2
  have hedge : pair ∈ (actualLinkSkeleton C.centers).edgeSet :=
    (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton C.centers)).mp
      (f.linkTriangle_valid C.prepared.general_position.no_three) pair hfe
  let e : ActualEdge C.centers := ⟨pair,hedge⟩
  have hzero : C.blockCycleChain e = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : C.blockCycleEdge i ≠ e := by
      intro heq
      have hm : (C.blockCycleEdge i).val ∈ f.linkTriangle.edges := by
        simpa only [heq] using hfe
      exact hfNot (C.blockFilling_face_of_cycleEdge i f hfFill hm)
    simp only [hne,ite_false]
  have hother (g : C.Face) (hge : e.val ∈ g.linkTriangle.edges) (hgf : g ≠ f) :
      C.blockFillingCoeff g = 0 := by
    by_contra hgz
    have hgFill : g ∈ C.blockFillingFaces :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgz⟩
    by_cases hgB : g ∈ C.blockFaces
    · exact hfNot (C.blockFilling_face_closed_across_edge e f g hfFill hgB hfe hge)
    · have hgbad : g ∈ bad := Finset.mem_filter.mpr ⟨hgFill,hgB⟩
      have hgmem : g ∈ bad.filter (fun h => pair ∈ h.linkTriangle.edges) :=
        Finset.mem_filter.mpr ⟨hgbad,hge⟩
      rw [hfset] at hgmem
      exact hgf (Finset.mem_singleton.mp hgmem)
  have hsum : (∑ g ∈ Finset.univ.filter
      (fun g : C.Face => e.val ∈ g.linkTriangle.edges), C.blockFillingCoeff g) =
      C.blockFillingCoeff f := by
    apply Finset.sum_eq_single f
    · intro g hg hgf
      exact hother g (Finset.mem_filter.mp hg).2 hgf
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfe⟩))
  have he := C.blockFilling_edge_equation e
  rw [hsum,hzero] at he
  exact (Finset.mem_filter.mp hfFill).2 he




end
end DiskCovering.N27.Classification.ActualCompetitor
