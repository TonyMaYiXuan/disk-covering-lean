module

public import DiskCovering.N22.Lower.Classification.AllSiteLinks
public import DiskCovering.N22.Lower.Classification.OutsideInteriorEdges

@[expose] public section

/-!
Local propagation in an actual F₂ filling.  A zero boundary coefficient on
every edge at a site makes all its incident face coefficients equal.  At
a boundary owner that common coefficient is zero, because an original
boundary edge has exactly one actual incident face.
-/

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (ActualFace StrictVoronoiCover actualEdgeUnit actualEdgeUnit_incidence)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.BoundaryEarFilling
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (actual_edge_has_face all_site_activeLink_connected boundaryFace boundaryFace_members boundaryFace_unique mem_pairFaces pairFaces pairFaces_card_le_two thirteen_le_boundary)

variable (D : StrictVoronoiCover)

def edge {x y : Fin D.m} (h : voronoiDualGraph D.center x y) : DiskCovering.N22.Lower.Classification.ActualEdge D.center :=
  ⟨s(x,y),(SimpleGraph.mem_edgeSet (G := DiskCovering.N22.Lower.Classification.actualLinkSkeleton D.center)).2 h⟩

theorem edgeUnit_incidence {x y : Fin D.m} (h : voronoiDualGraph D.center x y)
    (v : Fin D.m) :
    ((incidence DiskCovering.N22.Lower.Classification.actualEdgeSrc DiskCovering.N22.Lower.Classification.actualEdgeDst).mulVecLin (actualEdgeUnit (edge D h))) v=
      (if v=x then (1:ZMod 2) else 0)+(if v=y then 1 else 0) := by
  have hh := actualEdgeUnit_incidence (edge D h) v
  have he : s(DiskCovering.N22.Lower.Classification.actualEdgeSrc (edge D h),DiskCovering.N22.Lower.Classification.actualEdgeDst (edge D h))=s(x,y) :=
    DiskCovering.N22.Lower.Classification.actualEdge_endpoints (edge D h)
  rcases Sym2.eq_iff.mp he with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · simpa only [hs,ht] using hh
  · simpa only [hs,ht,add_comm] using hh

variable (coeff : D.Face→ZMod 2) (chain : DiskCovering.N22.Lower.Classification.ActualEdge D.center→ZMod 2)
  (hboundary : (∑ f,coeff f • DiskCovering.N22.Lower.Classification.actualEdgeFaceBoundary f)=chain)

include hboundary

theorem pair_sum_zero (v x : Fin D.m) (hvx : v≠x)
    (hz : ∀ e : DiskCovering.N22.Lower.Classification.ActualEdge D.center,v∈e.val→chain e=0)
    (hex : ∃ f : D.Face,v∈f.val ∧ x∈f.val) :
    (∑ f∈D.pairFaces v x,coeff f)=0 := by
  obtain ⟨f,hvf,hxf⟩ := hex
  let e := edge D (show voronoiDualGraph D.center v x from
    ⟨hvx,D.witness f,D.witness_nearest f hvf,D.witness_nearest f hxf⟩)
  have hb := congrFun hboundary e
  rw [hz e (by simp [e,edge])] at hb
  simpa [pairFaces,Finset.sum_filter,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    DiskCovering.N22.Lower.Classification.actualEdgeFaceBoundary,e,edge,DiskCovering.N22.Lower.Classification.ActualFace.linkTriangle_edge,hvx] using hb

theorem pair_coeff_eq (v x : Fin D.m) (hvx : v≠x)
    (hz : ∀ e : DiskCovering.N22.Lower.Classification.ActualEdge D.center,v∈e.val→chain e=0)
    (f g : D.Face) (hvf : v∈f.val) (hxf : x∈f.val)
    (hvg : v∈g.val) (hxg : x∈g.val) : coeff f=coeff g := by
  by_cases hfg : f=g
  · rw [hfg]
  · have hsub : ({f,g}:Finset D.Face)⊆D.pairFaces v x := by
      intro h hh
      rcases Finset.mem_insert.mp hh with he | hh
      · rw [he]
        exact (D.mem_pairFaces f v x).mpr ⟨hvf,hxf⟩
      · have he := Finset.mem_singleton.mp hh
        subst h
        exact (D.mem_pairFaces g v x).mpr ⟨hvg,hxg⟩
    have hpair : D.pairFaces v x={f,g} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le hsub
      simpa [hfg] using D.pairFaces_card_le_two v x hvx
    have hs := pair_sum_zero D coeff chain hboundary v x hvx hz ⟨f,hvf,hxf⟩
    simp only [hpair,Finset.sum_insert,Finset.mem_singleton,hfg,not_false_eq_true,
      Finset.sum_singleton] at hs
    have he : coeff f= -(coeff g) := eq_neg_of_add_eq_zero_left hs
    exact he.trans (ZMod.neg_eq_self_mod_two _)

/-- Connectedness here is the theorem for the actual complete site link.
No selected sublink, prescribed order, or face-adjacency premise is used. -/
theorem incident_coeff_eq (v : Fin D.m)
    (hz : ∀ e : DiskCovering.N22.Lower.Classification.ActualEdge D.center,v∈e.val→chain e=0)
    (f g : D.Face) (hvf : v∈f.val) (hvg : v∈g.val) : coeff f=coeff g := by
  let chosen : Neighbor D.center v→D.Face := fun a =>
    Classical.choose (D.actual_edge_has_face a.property)
  have hchosen (a : Neighbor D.center v) : v∈(chosen a).val ∧ a.val∈(chosen a).val :=
    Classical.choose_spec (D.actual_edge_has_face a.property)
  have hstep (a b : Neighbor D.center v) (hab : (activeLink D.center v).Adj a b) :
      coeff (chosen a)=coeff (chosen b) := by
    obtain ⟨hne,t,hvt,hat,hbt⟩ := (activeLink_adj_iff a b).mp hab
    exact (pair_coeff_eq D coeff chain hboundary v a.val a.property.1 hz
      (chosen a) t (hchosen a).1 (hchosen a).2 hvt hat).trans
      (pair_coeff_eq D coeff chain hboundary v b.val b.property.1 hz
        t (chosen b) hvt hbt (hchosen b).1 (hchosen b).2)
  have hwalk {a b : Neighbor D.center v} (p : (activeLink D.center v).Walk a b) :
      coeff (chosen a)=coeff (chosen b) := by
    induction p with
    | nil => rfl
    | cons hab p ih => exact (hstep _ _ hab).trans ih
  obtain ⟨a,haf,hav,_⟩ := face_exists_third_label f v v
  obtain ⟨b,hbg,hbv,_⟩ := face_exists_third_label g v v
  let a' : Neighbor D.center v :=
    ⟨a,hav.symm,D.witness f,D.witness_nearest f hvf,D.witness_nearest f haf⟩
  let b' : Neighbor D.center v :=
    ⟨b,hbv.symm,D.witness g,D.witness_nearest g hvg,D.witness_nearest g hbg⟩
  obtain ⟨p⟩ := (D.all_site_activeLink_connected v).preconnected a' b'
  exact (pair_coeff_eq D coeff chain hboundary v a hav.symm hz f (chosen a')
    hvf haf (hchosen a').1 (hchosen a').2).trans ((hwalk p).trans
      (pair_coeff_eq D coeff chain hboundary v b hbv.symm hz (chosen b') g
        (hchosen b').1 (hchosen b').2 hvg hbg))

theorem owner_coeff_zero (i : Fin D.B)
    (hz : ∀ e : DiskCovering.N22.Lower.Classification.ActualEdge D.center,D.boundary.owner i∈e.val→chain e=0)
    (f : D.Face) (hif : D.boundary.owner i∈f.val) : coeff f=0 := by
  let g := D.boundaryFace i
  have hg := D.boundaryFace_members i
  have hcount : 1 < D.boundary.count := by
    change 1 < D.B
    have := D.thirteen_le_boundary
    omega
  have hne := D.boundary.neighbor_labels_ne hcount i
  have hpair : D.pairFaces (D.boundary.owner i) (D.boundary.owner (D.boundary.next i))={g} := by
    ext t
    simp only [D.mem_pairFaces,Finset.mem_singleton]
    constructor
    · intro ht
      exact D.boundaryFace_unique i t ((t.linkTriangle_edge _ _).mpr ⟨hne,ht⟩)
    · intro ht
      subst t
      exact hg
  have hs := pair_sum_zero D coeff chain hboundary _ _ hne hz ⟨g,hg⟩
  have hg0 : coeff g=0 := by simpa only [hpair,Finset.sum_singleton] using hs
  exact (incident_coeff_eq D coeff chain hboundary _ hz f g hif hg.1).trans hg0

end StrictVoronoiCover.BoundaryEarFilling
end
end DiskCovering.N22.Lower.Residual.Classification
