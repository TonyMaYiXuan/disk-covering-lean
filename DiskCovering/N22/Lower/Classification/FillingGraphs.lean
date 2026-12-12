module

public import DiskCovering.N22.Lower.Classification.OriginStar
public import DiskCovering.N22.Lower.Classification.SubgraphChains

@[expose] public section

/-!
The two actual graphs cut out by the III filling.  The filling graph uses
all edges of its actual faces.  The complement graph keeps the original
cycle and all edges outside the filling, deleting only strict filling
edges.  Both graphs are connected in the one-extra-interior-site case.
All membership, separation and connectivity assertions below are derived
from the original Voronoi complex and its actual filling coefficients.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

theorem constant_of_finRotate {n : ℕ} (hn : 0<n) {α : Type*} (l : Fin n → α)
    (hstep : ∀ i,l i=l (finRotate n i)) : ∀ i,l i=l ⟨0,hn⟩ := by
  have hnat : ∀ j (hj : j<n),l ⟨j,hj⟩=l ⟨0,hn⟩ := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      have hpred : j<n := by omega
      have hnxt : finRotate n ⟨j,hpred⟩=⟨j+1,hj⟩ := by
        apply Fin.ext
        rw [finRotate_val,Nat.mod_eq_of_lt hj]
      exact (hnxt ▸ hstep ⟨j,hpred⟩).symm.trans (ih hpred)
  intro i
  exact hnat i.val i.isLt

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def cycleEdges : Finset (ActualEdge D.center) := Finset.univ.image C.skeletonEdge

def fillingEdges : Finset (ActualEdge D.center) :=
  Finset.univ.filter (fun e => ∃ f∈C.fillingFaces,e.val∈f.linkTriangle.edges)

def complementEdges : Finset (ActualEdge D.center) :=
  Finset.univ.filter (fun e => e∉C.fillingEdges ∨ e∈C.cycleEdges)

def fillingVertices : Finset (Fin D.m) := insert D.originSite C.cycleVertices

def complementVertices (_ : D.ActualAngularCycle) : Finset (Fin D.m) := Finset.univ.erase D.originSite

theorem mem_cycleEdges (e : ActualEdge D.center) :
    e∈C.cycleEdges ↔ ∃ i,e=C.skeletonEdge i := by
  simp only [cycleEdges,Finset.mem_image,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i,hi.symm⟩

theorem mem_fillingEdges (e : ActualEdge D.center) :
    e∈C.fillingEdges ↔ ∃ f∈C.fillingFaces,e.val∈f.linkTriangle.edges := by
  simp only [fillingEdges,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mem_complementEdges (e : ActualEdge D.center) :
    e∈C.complementEdges ↔ e∉C.fillingEdges ∨ e∈C.cycleEdges := by
  simp only [complementEdges,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cycleEdges_card : C.cycleEdges.card=C.cycle.length := by
  rw [cycleEdges,Finset.card_image_of_injective _ C.skeletonEdge_injective]
  simp

theorem cycleEdges_subset_fillingEdges : C.cycleEdges⊆C.fillingEdges := by
  intro e he
  obtain ⟨i,rfl⟩ := (C.mem_cycleEdges e).mp he
  obtain ⟨f,hf,hleft,hright⟩ := C.filling_cycle_edge_has_face i
  apply (C.mem_fillingEdges _).mpr
  refine ⟨f,hf,(f.linkTriangle_edge _ _).mpr ?_⟩
  exact ⟨(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 _ (C.cycle.edge_mem i),hleft,hright⟩

theorem cycleEdges_subset_complementEdges : C.cycleEdges⊆C.complementEdges := by
  intro e he
  exact (C.mem_complementEdges e).mpr (Or.inr he)

theorem fillingEdges_union_complementEdges :
    C.fillingEdges∪C.complementEdges=Finset.univ := by
  ext e
  simp only [Finset.mem_union,C.mem_complementEdges,Finset.mem_univ]
  tauto

theorem fillingEdges_inter_complementEdges :
    C.fillingEdges∩C.complementEdges=C.cycleEdges := by
  ext e
  simp only [Finset.mem_inter,C.mem_complementEdges]
  constructor
  · rintro ⟨he,h | h⟩
    · exact False.elim (h he)
    · exact h
  · intro he
    exact ⟨C.cycleEdges_subset_fillingEdges he,Or.inr he⟩

theorem edge_partition_card :
    C.fillingEdges.card+C.complementEdges.card=
      Fintype.card (ActualEdge D.center)+C.cycle.length := by
  have h := Finset.card_union_add_card_inter C.fillingEdges C.complementEdges
  rw [C.fillingEdges_union_complementEdges,C.fillingEdges_inter_complementEdges,
    Finset.card_univ,C.cycleEdges_card] at h
  omega

theorem edgeChain_zero_off_cycleEdges (e : ActualEdge D.center)
    (he : e∉C.cycleEdges) : C.edgeChain e=0 := by
  by_contra hz
  exact he ((C.mem_cycleEdges e).mpr (C.edgeChain_support e hz))

/-- A nonboundary edge cannot separate a selected and an unselected
actual face.  This is the original F₂ chain identity and the actual
at-most-two-face incidence theorem. -/
theorem filling_propagates_across_noncycle_edge (e : ActualEdge D.center)
    (he : e∉C.cycleEdges) (f g : D.Face) (hf : f∈C.fillingFaces)
    (hfe : e.val∈f.linkTriangle.edges) (hge : e.val∈g.linkTriangle.edges) :
    g∈C.fillingFaces := by
  by_cases hfg : f=g
  · simpa only [← hfg] using hf
  let x := actualEdgeSrc e
  let y := actualEdgeDst e
  have hxye : s(x,y)=e.val := actualEdge_endpoints e
  rw [← hxye] at hfe hge
  have hfp := (f.linkTriangle_edge x y).mp hfe
  have hgp := (g.linkTriangle_edge x y).mp hge
  have hsub : ({f,g} : Finset D.Face)⊆D.pairFaces x y := by
    intro h hh
    rcases Finset.mem_insert.mp hh with hEq | hh
    · exact hEq.symm ▸ (D.mem_pairFaces f x y).mpr hfp.2
    · have heq := Finset.mem_singleton.mp hh
      subst h
      exact (D.mem_pairFaces g x y).mpr hgp.2
  have hpairs : D.pairFaces x y={f,g} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le hsub
    simpa only [Finset.card_pair hfg] using D.pairFaces_card_le_two x y hfp.1
  have hchain := congrFun C.fillingCoeff_boundary e
  rw [C.edgeChain_zero_off_cycleEdges e he] at hchain
  have hmem (f : D.Face) : e.val ∈ f.linkTriangle.edges ↔ x ∈ f.val ∧ y ∈ f.val := by
    rw [← hxye]
    exact ⟨fun h => ((f.linkTriangle_edge x y).mp h).2,
      fun h => (f.linkTriangle_edge x y).mpr ⟨actualEdge_ne e,h⟩⟩
  have hsum : (∑ h∈D.pairFaces x y,C.fillingCoeff h)=0 := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualEdgeFaceBoundary,
      mul_ite,mul_one,mul_zero] at hchain
    simp only [DiskCovering.N22.Lower.Classification.StrictVoronoiCover.pairFaces,Finset.sum_filter]
    calc
      _ = ∑ f : D.Face, if e.val ∈ f.linkTriangle.edges then C.fillingCoeff f else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        exact if_congr (hmem f).symm rfl rfl
      _ = 0 := hchain
  rw [hpairs] at hsum
  have hfone : C.fillingCoeff f=1 := (Finset.mem_filter.mp hf).2
  have hg : C.fillingCoeff g=1 := by
    rcases C.fillingCoeff_zero_or_one g with hg | hg
    · simp [hfg,hfone,hg] at hsum
    · exact hg
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩

theorem complement_face_edges (f : D.Face) (hf : f∉C.fillingFaces)
    (e : ActualEdge D.center) (he : e.val∈f.linkTriangle.edges) :
    e∈C.complementEdges := by
  apply (C.mem_complementEdges e).mpr
  by_cases hc : e∈C.cycleEdges
  · exact Or.inr hc
  · left
    intro heF
    obtain ⟨g,hg,hge⟩ := (C.mem_fillingEdges e).mp heF
    exact hf (C.filling_propagates_across_noncycle_edge e hc g f hg hge he)

theorem filling_edge_endpoints
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (e : ActualEdge D.center) (he : e∈C.fillingEdges) :
    actualEdgeSrc e∈C.fillingVertices ∧ actualEdgeDst e∈C.fillingVertices := by
  obtain ⟨f,hf,hfe⟩ := (C.mem_fillingEdges e).mp he
  rw [← actualEdge_endpoints e] at hfe
  obtain ⟨_,hs,hd⟩ := (f.linkTriangle_edge _ _).mp hfe
  have hmem (x : Fin D.m) (hx : x∈f.val) : x∈C.fillingVertices := by
    rcases C.filling_vertices_one_remaining hinterior f hf x hx with h | ⟨i,hi⟩
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr ((C.mem_cycleVertices x).mpr ⟨i,hi.symm⟩))
  exact ⟨hmem _ hs,hmem _ hd⟩

theorem origin_incident_edge_in_filling (hoff : D.originSite∉C.cycleVertices)
    (e : ActualEdge D.center) (hx : D.originSite∈e.val) : e∈C.fillingEdges := by
  have hadj : VoronoiAdjacent D.center (actualEdgeSrc e) (actualEdgeDst e) :=
    actualEdge_adj e
  have hmake (j : Fin D.m) (hj : VoronoiAdjacent D.center D.originSite j)
      (heq : e.val=s(D.originSite,j)) : e∈C.fillingEdges := by
    obtain ⟨f,hxf,hjf⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face
      D.normalizedCover D.originSite_not_owner
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hj)
    exact (C.mem_fillingEdges e).mpr ⟨f,C.originSite_star_complete hoff f hxf,
      by rw [heq]; exact (f.linkTriangle_edge _ _).mpr ⟨hj.1,hxf,hjf⟩⟩
  rcases (actualEdge_mem e D.originSite).mpr hx with h | h
  · exact hmake (actualEdgeDst e) (h.symm ▸ hadj)
      (by rw [h]; exact (actualEdge_endpoints e).symm)
  · exact hmake (actualEdgeSrc e) (h.symm ▸ voronoiDualGraph_symmetric D.center hadj)
      (by rw [h]; exact (Sym2.eq_swap.trans (actualEdge_endpoints e)).symm)

theorem origin_not_mem_cycle_edge (hoff : D.originSite∉C.cycleVertices)
    (e : ActualEdge D.center) (he : e∈C.cycleEdges) : D.originSite∉e.val := by
  obtain ⟨i,rfl⟩ := (C.mem_cycleEdges e).mp he
  intro hx
  rcases Sym2.mem_iff.mp hx with h | h
  · exact hoff ((C.mem_cycleVertices _).mpr ⟨i,h.symm⟩)
  · exact hoff ((C.mem_cycleVertices _).mpr ⟨finRotate C.cycle.length i,h.symm⟩)

theorem complement_edge_endpoints (hoff : D.originSite∉C.cycleVertices)
    (e : ActualEdge D.center) (he : e∈C.complementEdges) :
    actualEdgeSrc e∈C.complementVertices ∧ actualEdgeDst e∈C.complementVertices := by
  have hn : D.originSite∉e.val := by
    intro hx
    rcases (C.mem_complementEdges e).mp he with h | h
    · exact h (C.origin_incident_edge_in_filling hoff e hx)
    · exact C.origin_not_mem_cycle_edge hoff e h hx
  have hs : actualEdgeSrc e≠D.originSite := by
    intro h
    exact hn ((actualEdge_mem e D.originSite).mp (Or.inl h.symm))
  have hd : actualEdgeDst e≠D.originSite := by
    intro h
    exact hn ((actualEdge_mem e D.originSite).mp (Or.inr h.symm))
  exact ⟨by simp [complementVertices,hs],by simp [complementVertices,hd]⟩

theorem cycle_labels_constant (l : Fin D.m → ZMod 2)
    (hstep : ∀ i,l (C.cycle.vertex i)=l (C.cycle.vertex (finRotate C.cycle.length i)))
    (x : Fin D.m) (hx : x∈C.cycleVertices) :
    l x=l (C.cycle.vertex ⟨0,C.cycle.length_pos⟩) := by
  obtain ⟨i,rfl⟩ := (C.mem_cycleVertices x).mp hx
  exact constant_of_finRotate C.cycle.length_pos (fun i => l (C.cycle.vertex i)) hstep i

theorem labels_equal_of_pair (l : Fin D.m → ZMod 2)
    (e : ActualEdge D.center) (he : l (actualEdgeSrc e)=l (actualEdgeDst e))
    (x y : Fin D.m) (hxy : s(x,y)=e.val) : l x=l y := by
  have h := (actualEdge_endpoints e).trans hxy.symm
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simpa only [h1,h2] using he
  · simpa only [h1,h2] using he.symm

theorem filling_labels_constant (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices)
    (l : Fin D.m → ZMod 2)
    (hedge : ∀ e∈C.fillingEdges,l (actualEdgeSrc e)=l (actualEdgeDst e))
    (x : Fin D.m) (hx : x∈C.fillingVertices) :
    l x=l (C.cycle.vertex ⟨0,C.cycle.length_pos⟩) := by
  have hcycle (i : Fin C.cycle.length) :
      l (C.cycle.vertex i)=l (C.cycle.vertex (finRotate C.cycle.length i)) := by
    apply labels_equal_of_pair l (C.skeletonEdge i)
      (hedge _ (C.cycleEdges_subset_fillingEdges (by simp [cycleEdges])))
    rfl
  have hX : l D.originSite=l (C.cycle.vertex ⟨0,C.cycle.length_pos⟩) := by
    obtain ⟨f,hf,hXf⟩ := C.originSite_incident_filling hoff
    obtain ⟨y,hy,hyX,_⟩ := face_exists_third_label f D.originSite D.originSite
    have hyC : y∈C.cycleVertices := by
      rcases C.filling_vertices_one_remaining hinterior f hf y hy with h | ⟨i,hi⟩
      · exact False.elim (hyX h)
      · exact (C.mem_cycleVertices y).mpr ⟨i,hi.symm⟩
    let e : ActualEdge D.center := ⟨s(D.originSite,y),by
      exact (SimpleGraph.mem_edgeSet (G := actualLinkSkeleton D.center)).2
        ⟨hyX.symm,D.witness f,D.witness_nearest f hXf,D.witness_nearest f hy⟩⟩
    have heF : e∈C.fillingEdges := (C.mem_fillingEdges e).mpr
      ⟨f,hf,(f.linkTriangle_edge _ _).mpr ⟨hyX.symm,hXf,hy⟩⟩
    exact (labels_equal_of_pair l e (hedge e heF) _ _ rfl).trans
      (C.cycle_labels_constant l hcycle y hyC)
  rcases Finset.mem_insert.mp hx with h | h
  · simpa only [h] using hX
  · exact C.cycle_labels_constant l hcycle x h

theorem filling_graph_connected (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    LabelConnected
      (DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeSrc C.fillingVertices C.fillingEdges
        (fun e he => (C.filling_edge_endpoints hinterior e he).1))
      (DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeDst C.fillingVertices C.fillingEdges
        (fun e he => (C.filling_edge_endpoints hinterior e he).2)) := by
  intro l hl u v
  let L : Fin D.m → ZMod 2 := fun x =>
    if hx : x∈C.fillingVertices then l ⟨x,hx⟩ else 0
  have hL (e : ActualEdge D.center) (he : e∈C.fillingEdges) :
      L (actualEdgeSrc e)=L (actualEdgeDst e) := by
    have h := hl ⟨e,he⟩
    simpa only [L,DiskCovering.N22.Lower.Classification.SubgraphChains.source,
      dite_eq_left (C.filling_edge_endpoints hinterior e he).1,
      dite_eq_left (C.filling_edge_endpoints hinterior e he).2] using h
  have hu := C.filling_labels_constant hoff hinterior L hL u.val u.property
  have hv := C.filling_labels_constant hoff hinterior L hL v.val v.property
  simpa only [L,dite_eq_left u.property,dite_eq_left v.property] using hu.trans hv.symm

theorem complement_graph_connected (hoff : D.originSite∉C.cycleVertices)
    (hinterior : D.interiorSites=insert D.originSite C.cycleVertices) :
    LabelConnected
      (DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeSrc C.complementVertices C.complementEdges
        (fun e he => (C.complement_edge_endpoints hoff e he).1))
      (DiskCovering.N22.Lower.Classification.SubgraphChains.source actualEdgeDst C.complementVertices C.complementEdges
        (fun e he => (C.complement_edge_endpoints hoff e he).2)) := by
  intro l hl u v
  let root : Fin D.m := C.cycle.vertex ⟨0,C.cycle.length_pos⟩
  have hroot : root∈C.complementVertices := by
    have hne : root≠D.originSite := by
      intro h
      exact hoff ((C.mem_cycleVertices _).mpr ⟨⟨0,C.cycle.length_pos⟩,h⟩)
    simp [complementVertices,hne]
  let L : Fin D.m → ZMod 2 := fun x =>
    if hx : x∈C.complementVertices then l ⟨x,hx⟩ else l ⟨root,hroot⟩
  have hL (e : ActualEdge D.center) (he : e∈C.complementEdges) :
      L (actualEdgeSrc e)=L (actualEdgeDst e) := by
    have h := hl ⟨e,he⟩
    simpa only [L,DiskCovering.N22.Lower.Classification.SubgraphChains.source,
      dite_eq_left (C.complement_edge_endpoints hoff e he).1,
      dite_eq_left (C.complement_edge_endpoints hoff e he).2] using h
  have hcycle (i : Fin C.cycle.length) :
      L (C.cycle.vertex i)=L (C.cycle.vertex (finRotate C.cycle.length i)) := by
    apply labels_equal_of_pair L (C.skeletonEdge i)
      (hL _ (C.cycleEdges_subset_complementEdges (by simp [cycleEdges])))
    rfl
  have hFV (x : Fin D.m) (hx : x∈C.fillingVertices) : L x=L root := by
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      have hn : D.originSite ∉ C.complementVertices := by simp [complementVertices]
      simp only [L,dite_eq_right hn,dite_eq_left hroot]
    · exact C.cycle_labels_constant L hcycle x h
  have hglobal (e : ActualEdge D.center) : L (actualEdgeSrc e)=L (actualEdgeDst e) := by
    by_cases he : e∈C.complementEdges
    · exact hL e he
    · have heF : e∈C.fillingEdges := by
        by_contra heF
        exact he ((C.mem_complementEdges e).mpr (Or.inl heF))
      have hends := C.filling_edge_endpoints hinterior e heF
      exact (hFV _ hends.1).trans (hFV _ hends.2).symm
  have h := D.actualEdge_labelConnected L hglobal u.val v.val
  simpa only [L,dite_eq_left u.property,dite_eq_left v.property] using h

theorem fillingVertices_card (hoff : D.originSite∉C.cycleVertices) :
    C.fillingVertices.card=C.cycle.length+1 := by
  rw [fillingVertices,Finset.card_insert_of_notMem hoff,C.cycleVertices_card]

theorem complementVertices_card : C.complementVertices.card+1=D.m := by
  have h := Finset.card_erase_add_one (s := (Finset.univ : Finset (Fin D.m)))
    (a := D.originSite) (Finset.mem_univ _)
  simpa only [complementVertices,Finset.card_univ,Fintype.card_fin] using h

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
