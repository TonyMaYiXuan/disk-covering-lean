module

public import DiskCovering.N22.Lower.Classification.FillingEuler
public import DiskCovering.N22.Lower.Classification.BalancedSubcycle

@[expose] public section

/-!
The actual inner-ear / full-wheel alternative.  Euler and triangle
incidence imply that a filling with no two-boundary-edge face has exactly
one C edge in every face.  The complete actual origin star then has a
nonempty balanced boundary contained in C, hence that boundary is all C.
A face with two C edges is proved to use three consecutive original C
labels; arbitrary triangles among the C labels are not called ears.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def faceCycleEdges (f : D.Face) : Finset (ActualEdge D.center) :=
  C.cycleEdges.filter (fun e => e.val∈f.linkTriangle.edges)

def InnerEar : Prop := ∃ i : Fin C.cycle.length,∃ f∈C.fillingFaces,
  f.val={C.cycle.vertex (C.previous i),C.cycle.vertex i,
    C.cycle.vertex (finRotate C.cycle.length i)}

def FullWheel : Prop := ∀ i : Fin C.cycle.length,∃ f:D.Face,
  f.val={D.originSite,C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i)}

theorem next_next_ne_self (i : Fin C.cycle.length) :
    finRotate C.cycle.length (finRotate C.cycle.length i)≠i := by
  intro h
  have he := C.cycle.edge_mem (finRotate C.cycle.length i)
  rw [h] at he
  exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 _ (C.cycle.edge_mem i) he

theorem previous_ne_next (i : Fin C.cycle.length) :
    C.previous i≠finRotate C.cycle.length i := by
  intro h
  have hn := C.next_previous i
  rw [h] at hn
  exact C.next_next_ne_self i hn

theorem faceCycleEdges_sum :
    (∑ f∈C.fillingFaces,(C.faceCycleEdges f).card)=C.cycle.length := by
  calc
    _ = ∑ f∈C.fillingFaces,∑ e∈C.cycleEdges,
        if e.val∈f.linkTriangle.edges then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro f _
          simp [faceCycleEdges]
    _ = ∑ e∈C.cycleEdges,∑ f∈C.fillingFaces,
        if e.val∈f.linkTriangle.edges then 1 else 0 := by rw [Finset.sum_comm]
    _ = ∑ e∈C.cycleEdges,1 := by
      apply Finset.sum_congr rfl
      intro e he
      have h := C.filling_edge_incidence e (C.cycleEdges_subset_fillingEdges he)
      simpa [ite_eq_left he] using h
    _ = _ := by simp [C.cycleEdges_card]

theorem all_faces_one_cycle_edge
    (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (hle : ∀ f∈C.fillingFaces,(C.faceCycleEdges f).card≤1) :
    ∀ f∈C.fillingFaces,(C.faceCycleEdges f).card=1 := by
  intro f hf
  by_contra hne
  have hstrict : (∑ g∈C.fillingFaces,(C.faceCycleEdges g).card)<
      ∑ _g∈C.fillingFaces,1 := by
    apply Finset.sum_lt_sum hle
    exact ⟨f,hf,by have h := hle f hf; omega⟩
  have hcount := C.fillingFaces_card_eq_length hoff hinterior
  simp [C.faceCycleEdges_sum,hcount] at hstrict

theorem ear_of_successive_cycle_edges (i : Fin C.cycle.length)
    (f : D.Face) (hf : f∈C.fillingFaces)
    (hleft : (C.skeletonEdge i).val∈f.linkTriangle.edges)
    (hright : (C.skeletonEdge (finRotate C.cycle.length i)).val∈f.linkTriangle.edges) :
    C.InnerEar := by
  have hL := ((f.linkTriangle_edge _ _).mp hleft).2
  have hR := ((f.linkTriangle_edge _ _).mp hright).2
  let j := finRotate C.cycle.length i
  have hp : C.previous j=i := (finRotate C.cycle.length).symm_apply_apply i
  refine ⟨j,f,hf,?_⟩
  rw [hp]
  exact f.eq_three_members
    (C.cycle.vertex_injective.ne (C.next_ne_self i).symm)
    (C.cycle.vertex_injective.ne (C.next_next_ne_self i).symm)
    (C.cycle.vertex_injective.ne (C.next_ne_self j).symm)
    hL.1 hL.2 hR.2

/-- Two original cycle edges in one actual triangle must be consecutive;
otherwise that triangle would contain four different actual site labels. -/
theorem inner_ear_of_two_cycle_edges (f : D.Face) (hf : f∈C.fillingFaces)
    (htwo : 2≤(C.faceCycleEdges f).card) : C.InnerEar := by
  have hex : ∃ e∈C.faceCycleEdges f,∃ d∈C.faceCycleEdges f,e≠d := by
    by_contra! h
    have hcard : (C.faceCycleEdges f).card≤1 := Finset.card_le_one.mpr h
    omega
  obtain ⟨e,he,d,hd,hed⟩ := hex
  have heC := (Finset.mem_filter.mp he).1
  have hdC := (Finset.mem_filter.mp hd).1
  have hef := (Finset.mem_filter.mp he).2
  have hdf := (Finset.mem_filter.mp hd).2
  obtain ⟨i,rfl⟩ := (C.mem_cycleEdges e).mp heC
  obtain ⟨j,rfl⟩ := (C.mem_cycleEdges d).mp hdC
  have hij : i≠j := by intro h; exact hed (congrArg C.skeletonEdge h)
  by_cases hji : j=finRotate C.cycle.length i
  · subst j
    exact C.ear_of_successive_cycle_edges i f hf hef hdf
  by_cases hij' : i=finRotate C.cycle.length j
  · subst i
    exact C.ear_of_successive_cycle_edges j f hf hdf hef
  have hp := ((f.linkTriangle_edge _ _).mp hef).2
  have hq := ((f.linkTriangle_edge _ _).mp hdf).2
  let S : Finset (Fin D.m) := {C.cycle.vertex i,
    C.cycle.vertex (finRotate C.cycle.length i),C.cycle.vertex j,
    C.cycle.vertex (finRotate C.cycle.length j)}
  have hS : S⊆f.val := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hp.1
    · exact hp.2
    · exact hq.1
    · exact hq.2
  have hcard : S.card=4 := by
    have h1 := C.cycle.vertex_injective.ne (C.next_ne_self i).symm
    have h2 := C.cycle.vertex_injective.ne hij
    have h3 := C.cycle.vertex_injective.ne hij'
    have h4 := C.cycle.vertex_injective.ne (Ne.symm hji)
    have h5 := C.cycle.vertex_injective.ne ((finRotate C.cycle.length).injective.ne hij)
    have h6 := C.cycle.vertex_injective.ne (C.next_ne_self j).symm
    simp [S,-finRotate_apply,h1,h2,h3,h4,h5,h6]
  have hle := Finset.card_le_card hS
  rw [hcard,f.card] at hle
  omega

def originStarFaces : Finset D.Face :=
  C.fillingFaces.filter (fun f => D.originSite∈f.val)

theorem originStarFaces_nonempty (hoff : D.originSite∉C.cycleVertices) :
    C.originStarFaces.Nonempty := by
  obtain ⟨f,hf,hXf⟩ := C.originSite_incident_filling hoff
  exact ⟨f,Finset.mem_filter.mpr ⟨hf,hXf⟩⟩

theorem originStar_boundary_avoids_origin (hoff : D.originSite∉C.cycleVertices)
    (e : Fin D.m×Fin D.m) (he : e∈actualDirectedBoundary C.originStarFaces) :
    e.1≠D.originSite ∧ e.2≠D.originSite := by
  have hsub : C.originStarFaces⊆C.fillingFaces := Finset.filter_subset _ _
  have hall : e∈actualDirectedEdges C.fillingFaces :=
    actualDirectedEdges_mono hsub (Finset.mem_filter.mp he).1
  have hnrev := (Finset.mem_filter.mp he).2
  have hnot (hX : e.1=D.originSite ∨ e.2=D.originSite) : False := by
    by_cases hrev : e.swap∈actualDirectedEdges C.fillingFaces
    · obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp hrev
      obtain ⟨_,_,_,_,h1,h2,_,_⟩ :=
        f.positive_edge_side D.prepared.general_position.no_three e.swap hfe
      have hXf : D.originSite∈f.val := by
        rcases hX with h | h
        · change e.1 ∈ f.val at h2
          exact h ▸ h2
        · change e.2 ∈ f.val at h1
          exact h ▸ h1
      exact hnrev (Finset.mem_biUnion.mpr
        ⟨f,Finset.mem_filter.mpr ⟨hf,hXf⟩,hfe⟩)
    · have hboundary : e∈actualDirectedBoundary C.fillingFaces :=
        Finset.mem_filter.mpr ⟨hall,hrev⟩
      rw [C.filling_boundary_eq_cycle] at hboundary
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hboundary
      rcases hX with h | h
      · exact hoff ((C.mem_cycleVertices _).mpr ⟨i,h⟩)
      · exact hoff ((C.mem_cycleVertices _).mpr ⟨finRotate C.cycle.length i,h⟩)
  exact ⟨fun h => hnot (Or.inl h),fun h => hnot (Or.inr h)⟩

theorem filling_positive_edge_of_cycle_pair (e : Fin D.m×Fin D.m)
    (he : e∈actualDirectedEdges C.fillingFaces)
    (d : ActualEdge D.center) (hd : d∈C.cycleEdges)
    (hpair : s(e.1,e.2)=d.val) : e∈C.cycle.edges := by
  obtain ⟨i,rfl⟩ := (C.mem_cycleEdges d).mp hd
  rcases Sym2.eq_iff.mp hpair with h | h
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext h.1.symm h.2.symm⟩
  · have hno := (Finset.mem_filter.mp (C.cycle.edge_mem i)).2
    have hIII := actualDirectedEdges_mono C.fillingFaces_subset_III he
    exact False.elim (hno (by
      have heq : e=(C.cycle.vertex (finRotate C.cycle.length i),C.cycle.vertex i) :=
        Prod.ext h.1 h.2
      rw [heq] at hIII
      exact hIII))

theorem originStar_boundary_subset_cycle (hoff : D.originSite∉C.cycleVertices)
    (hone : ∀ f∈C.fillingFaces,(C.faceCycleEdges f).card=1) :
    actualDirectedBoundary C.originStarFaces⊆C.cycle.edges := by
  intro e he
  have hends := C.originStar_boundary_avoids_origin hoff e he
  obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  have hfF := (Finset.mem_filter.mp hf).1
  have hXf := (Finset.mem_filter.mp hf).2
  obtain ⟨hne,_,_,_,h1,h2,_,_⟩ :=
    f.positive_edge_side D.prepared.general_position.no_three e hfe
  have hface := f.eq_three_members hends.1.symm hends.2.symm hne hXf h1 h2
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (by rw [hone f hfF]; omega :
    0<(C.faceCycleEdges f).card)
  have hdC := (Finset.mem_filter.mp hd).1
  have hdf := (Finset.mem_filter.mp hd).2
  have hdX := C.origin_not_mem_cycle_edge hoff d hdC
  have hdsrcX : actualEdgeSrc d≠D.originSite := by
    intro h
    exact hdX ((actualEdge_mem d _).mp (Or.inl h.symm))
  have hddstX : actualEdgeDst d≠D.originSite := by
    intro h
    exact hdX ((actualEdge_mem d _).mp (Or.inr h.symm))
  rw [← actualEdge_endpoints d] at hdf
  have hp := ((f.linkTriangle_edge _ _).mp hdf).2
  have hs : actualEdgeSrc d=e.1 ∨ actualEdgeSrc d=e.2 := by
    rw [hface] at hp
    simpa only [Finset.mem_insert,Finset.mem_singleton,hdsrcX,false_or] using hp.1
  have ht : actualEdgeDst d=e.1 ∨ actualEdgeDst d=e.2 := by
    rw [hface] at hp
    simpa only [Finset.mem_insert,Finset.mem_singleton,hddstX,false_or] using hp.2
  have hpair : s(e.1,e.2)=d.val := by
    rw [← actualEdge_endpoints d]
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact False.elim (actualEdge_ne d (hs.trans ht.symm))
    · rw [hs,ht]
    · rw [hs,ht,Sym2.eq_swap]
    · exact False.elim (actualEdge_ne d (hs.trans ht.symm))
  exact C.filling_positive_edge_of_cycle_pair e
    (Finset.mem_biUnion.mpr ⟨f,hfF,hfe⟩) d hdC hpair

theorem fullWheel_of_one_cycle_edge_per_face
    (hoff : D.originSite∉C.cycleVertices)
    (hone : ∀ f∈C.fillingFaces,(C.faceCycleEdges f).card=1) : C.FullWheel := by
  have hbal : Balanced (actualDirectedBoundary C.originStarFaces) := by
    intro v
    exact actualDirectedBoundary_balanced D.distinct D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
      C.originStarFaces v
  have hboundary := balanced_subcycle_eq C.cycle
    (actualDirectedBoundary C.originStarFaces)
    (C.originStar_boundary_subset_cycle hoff hone) hbal
    (D.actual_boundary_nonempty C.originStarFaces (C.originStarFaces_nonempty hoff))
  intro i
  have he : (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))∈
      actualDirectedBoundary C.originStarFaces := by
    rw [hboundary]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  have hXf := (Finset.mem_filter.mp hf).2
  obtain ⟨hne,_,_,_,h1,h2,_,_⟩ :=
    f.positive_edge_side D.prepared.general_position.no_three _ hfe
  have hX1 : D.originSite≠C.cycle.vertex i := by
    intro h
    exact hoff ((C.mem_cycleVertices _).mpr ⟨i,h.symm⟩)
  have hX2 : D.originSite≠C.cycle.vertex (finRotate C.cycle.length i) := by
    intro h
    exact hoff ((C.mem_cycleVertices _).mpr ⟨finRotate C.cycle.length i,h.symm⟩)
  exact ⟨f,f.eq_three_members hX1 hX2 hne hXf h1 h2⟩

/-- The alternative preserves the actual face objects and the exact
consecutive original cycle labels. -/
theorem actual_inner_ear_or_full_wheel (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    C.InnerEar ∨ C.FullWheel := by
  by_cases hear : ∃ f∈C.fillingFaces,2≤(C.faceCycleEdges f).card
  · obtain ⟨f,hf,htwo⟩ := hear
    exact Or.inl (C.inner_ear_of_two_cycle_edges f hf htwo)
  · right
    apply C.fullWheel_of_one_cycle_edge_per_face hoff
    apply C.all_faces_one_cycle_edge hoff hinterior
    intro f hf
    have h : ¬ 2 ≤ (C.faceCycleEdges f).card := fun ht => hear ⟨f,hf,ht⟩
    omega

theorem thirteen_eight_inner_ear_or_full_wheel (hB : D.B=13) (hk : C.cycle.length=8) :
    C.InnerEar ∨ C.FullWheel :=
  C.actual_inner_ear_or_full_wheel (C.thirteen_eight_origin_off hB hk)
    (C.thirteen_eight_complete_count hB hk).2.2

theorem fourteen_seven_inner_ear_or_full_wheel (hB : D.B=14) (hk : C.cycle.length=7) :
    C.InnerEar ∨ C.FullWheel :=
  C.actual_inner_ear_or_full_wheel (C.fourteen_seven_origin_off hB hk)
    (C.fourteen_seven_complete_count hB hk).2.2

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
