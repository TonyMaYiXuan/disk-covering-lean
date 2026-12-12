module

public import DiskCovering.N12.Lower.Classification.BoundaryLabels

@[expose] public section

/-! The formal two-boundary-label child really is the empty edge.  In the
two extreme root-face cases no face or interior label survives on that
side; this is proved from the original connected links and incidence one. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem reachable_in_pair {V : Type*} (G : SimpleGraph V) (a b : V)
    (ha : ∀ x, G.Adj a x → x=b) (hb : ∀ x, G.Adj b x → x=a)
    {x : V} (hx : G.Reachable a x) : x=a ∨ x=b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hx
  induction hx with
  | refl => exact Or.inl rfl
  | @tail u v huv hadj ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (ha v hadj)
      · exact Or.inl (hb v hadj)

private theorem connected_two_leaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (a b : V)
    (ha : G.degree a=1) (hb : G.degree b=1) (hab : G.Adj a b) (x : V) :
    x=a ∨ x=b :=
  reachable_in_pair G a b (unique_neighbor_of_degree_one G ha hab)
    (unique_neighbor_of_degree_one G hb hab.symm) (hG.preconnected a x)

private theorem reachable_from_isolated {V : Type*} (G : SimpleGraph V) (a : V)
    (ha : ∀ x, ¬ G.Adj a x) {x : V} (h : G.Reachable a x) : x=a := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail u v huv hadj ih =>
      subst u
      exact False.elim (ha v hadj)

private theorem deleted_leaf_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (ha : G.degree a=1) (hab : G.Adj a b) :
    ∀ x, ¬ (G.deleteEdges {s(a,b)}).Adj a x := by
  intro x hx
  have hh := SimpleGraph.deleteEdges_adj.mp hx
  have he := unique_neighbor_of_degree_one G ha hab x hh.1
  subst x
  simpa using hh.2

private theorem split_adj_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (side : V → Bool) {x y : V ⊕ Unit}
    (h : (splitGraph G v side).Adj x y) :
    ∃ a b, G.Adj a b ∧ splitEnd v side a b=x ∧ splitEnd v side b a=y := by
  change s(x,y) ∈ (splitGraph G v side).edgeSet at h
  rw [splitGraph_edgeSet] at h
  obtain ⟨e,he,heq⟩ := h
  obtain ⟨a,b⟩ := e
  rw [splitEdge_mk] at heq
  rcases Sym2.eq_iff.mp heq with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact ⟨a,b,he,hx,hy⟩
  · exact ⟨b,a,(show G.Adj a b from he).symm,hy,hx⟩

private theorem boundaryPair_swap {B u v : ℕ} (h : boundaryPair B u v) :
    boundaryPair B v u := ⟨h.2.1,h.1,h.2.2.symm⟩

namespace BoundaryRoot
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

def endpointAtVertex (side : Bool) : {x : Fin (B+I) // siteAdj (B+I) fs r.vertex x} :=
  if side then r.rightAtVertex else r.leftAtVertex

def endpoint (side : Bool) : Fin (B+I) := (r.endpointAtVertex side).val

def splitCopy (side : Bool) : Fin (B+I) ⊕ Unit :=
  if side then Sum.inr () else Sum.inl r.vertex

theorem endpoint_ne (side : Bool) : r.endpoint side ≠ r.endpoint (!side) := by
  cases side
  · exact D.root_endpoints_ne
  · exact D.root_endpoints_ne.symm

theorem endpoint_ne_vertex (side : Bool) : r.endpoint side ≠ r.vertex :=
  (r.endpointAtVertex side).property.1.symm

theorem endpoint_lt (side : Bool) : (r.endpoint side).val < B := by
  have hB := D.boundary_ge_three
  cases side <;> dsimp [endpoint,endpointAtVertex,leftAtVertex,rightAtVertex,
    DiskCovering.N12.Lower.Classification.LegalDisk.rootLeft,DiskCovering.N12.Lower.Classification.LegalDisk.rootRight] <;> omega

theorem endpoint_contains (side : Bool) : containsVertex fs r.face (r.endpoint side).val := by
  cases side
  · exact r.root_contains_left
  · exact r.root_contains_right

theorem vertex_contains : containsVertex fs r.face r.vertex.val := by
  exact r.root_contains_vertex

theorem endpoints_boundary (side : Bool) :
    boundaryPair B (r.endpoint side).val (r.endpoint (!side)).val := by
  cases side
  · exact D.root_boundaryPair
  · exact boundaryPair_swap D.root_boundaryPair

def vertexAtEndpoint (side : Bool) :
    {x : Fin (B+I) // siteAdj (B+I) fs (r.endpoint side) x} :=
  ⟨r.vertex,(show (siteGraph (B+I) fs).Adj r.vertex (r.endpoint side) from
    (r.endpointAtVertex side).property).symm⟩

def otherAtEndpoint (side : Bool) :
    {x : Fin (B+I) // siteAdj (B+I) fs (r.endpoint side) x} :=
  ⟨r.endpoint (!side),r.endpoint_ne side,r.face,r.endpoint_contains side,
    r.endpoint_contains (!side)⟩

theorem endpoint_link_edge (side : Bool) :
    (linkGraph (B+I) fs (r.endpoint side)).Adj
      (r.vertexAtEndpoint side) (r.otherAtEndpoint side) := by
  refine ⟨?_,r.face,r.endpoint_contains side,r.vertex_contains,r.endpoint_contains (!side)⟩
  intro he
  exact r.endpoint_ne_vertex (!side) (congrArg Subtype.val he).symm

theorem endpoint_neighbors (side : Bool)
    (hbd : boundaryPair B (r.endpoint side).val r.vertex.val)
    (x : Fin (B+I)) (hx : siteAdj (B+I) fs (r.endpoint side) x) :
    x=r.vertex ∨ x=r.endpoint (!side) := by
  have ha : (linkGraph (B+I) fs (r.endpoint side)).degree (r.vertexAtEndpoint side)=1 := by
    rw [D.link_degree]
    change pairFaceCount fs (r.endpoint side).val r.vertex.val = 1
    rw [D.pair_incidence (r.endpoint side) r.vertex (r.endpoint_ne_vertex side),
      ite_eq_left hbd]
  have hb : (linkGraph (B+I) fs (r.endpoint side)).degree (r.otherAtEndpoint side)=1 := by
    rw [D.link_degree]
    change pairFaceCount fs (r.endpoint side).val (r.endpoint (!side)).val = 1
    rw [D.pair_incidence (r.endpoint side) (r.endpoint (!side)) (r.endpoint_ne side),
      ite_eq_left (r.endpoints_boundary side)]
  rcases connected_two_leaves _ (D.links_connected (r.endpoint side))
      (r.vertexAtEndpoint side) (r.otherAtEndpoint side) ha hb
      (r.endpoint_link_edge side) ⟨x,hx⟩ with he | he
  · exact Or.inl (congrArg Subtype.val he)
  · exact Or.inr (congrArg Subtype.val he)

theorem endpoint_localSide (side : Bool) : r.localSide (r.endpointAtVertex side)=side := by
  cases side
  · exact r.localSide_left
  · exact r.localSide_right

theorem endpoint_splitSide (side : Bool) : r.splitSide (r.endpoint side)=side := by
  exact (r.extendSide_neighbor r.localSide (r.endpointAtVertex side)).trans
    (r.endpoint_localSide side)

theorem localSide_reaches (side : Bool)
    (a : {x : Fin (B+I) // siteAdj (B+I) fs r.vertex x})
    (ha : r.localSide a=side) :
    ((linkGraph (B+I) fs r.vertex).deleteEdges {s(r.leftAtVertex,r.rightAtVertex)}).Reachable
      (r.endpointAtVertex side) a := by
  cases side
  · have hn : ¬ ((linkGraph (B+I) fs r.vertex).deleteEdges
        {s(r.leftAtVertex,r.rightAtVertex)}).Reachable r.rightAtVertex a := by
      intro h
      have ht : r.localSide a=true := by simp [localSide,h]
      simp_all
    exact (r.deleted_link_two_components.2 a).resolve_right hn
  · exact of_decide_eq_true ha

theorem empty_local_side (side : Bool)
    (hbd : boundaryPair B (r.endpoint side).val r.vertex.val)
    (x : Fin (B+I)) (hx : siteAdj (B+I) fs r.vertex x)
    (hs : r.splitSide x=side) : x=r.endpoint side := by
  have hd : (linkGraph (B+I) fs r.vertex).degree (r.endpointAtVertex side)=1 := by
    rw [D.link_degree]
    change pairFaceCount fs r.vertex.val (r.endpoint side).val = 1
    rw [D.pair_incidence r.vertex (r.endpoint side) (r.endpoint_ne_vertex side).symm,
      ite_eq_left (boundaryPair_swap hbd)]
  have he : (linkGraph (B+I) fs r.vertex).Adj
      (r.endpointAtVertex side) (r.endpointAtVertex (!side)) := by
    cases side
    · exact r.opposite_link_edge
    · exact r.opposite_link_edge.symm
  have hiso := deleted_leaf_isolated _ (r.endpointAtVertex side)
    (r.endpointAtVertex (!side)) hd he
  have heq : s(r.endpointAtVertex side,r.endpointAtVertex (!side)) =
      s(r.leftAtVertex,r.rightAtVertex) := by
    cases side <;> simp [endpointAtVertex,Sym2.eq_swap]
  rw [heq] at hiso
  have hlocal : r.localSide ⟨x,hx⟩=side := by
    rw [← r.extendSide_neighbor r.localSide ⟨x,hx⟩]
    exact hs
  have hr := r.localSide_reaches side ⟨x,hx⟩ hlocal
  exact congrArg Subtype.val (reachable_from_isolated _ _ hiso hr)

theorem split_endpoint_neighbor (side : Bool)
    (hbd : boundaryPair B (r.endpoint side).val r.vertex.val)
    (x : Fin (B+I) ⊕ Unit)
    (hx : r.splitSkeleton.Adj (Sum.inl (r.endpoint side)) x) : x=r.splitCopy side := by
  obtain ⟨a,b,hab,ha,hb⟩ := split_adj_lift r.erasedSkeleton r.vertex r.splitSide hx
  have ha' : a=r.endpoint side := by
    have hh := congrArg (collapseVertex r.vertex) ha
    rw [collapse_splitEnd] at hh
    exact hh
  subst a
  have hdel : (siteGraph (B+I) fs).Adj (r.endpoint side) b ∧
      s(r.endpoint side,b) ∉ ({s(D.rootLeft,D.rootRight)} : Set (Sym2 (Fin (B+I)))) := by
    simpa only [erasedSkeleton,SimpleGraph.deleteEdges_adj] using hab
  rcases r.endpoint_neighbors side hbd b hdel.1 with h | h
  · subst b
    have hh : splitEnd r.vertex r.splitSide r.vertex (r.endpoint side)=r.splitCopy side := by
      cases side <;> simp [splitEnd,splitCopy,r.endpoint_splitSide]
    exact hb.symm.trans hh
  · subst b
    have he : s(r.endpoint side,r.endpoint (!side))=s(D.rootLeft,D.rootRight) := by
      cases side <;> simp [endpoint,endpointAtVertex,leftAtVertex,rightAtVertex,Sym2.eq_swap]
    exact False.elim (hdel.2 (by simp [he]))

theorem split_copy_neighbor (side : Bool)
    (hbd : boundaryPair B (r.endpoint side).val r.vertex.val)
    (x : Fin (B+I) ⊕ Unit)
    (hx : r.splitSkeleton.Adj (r.splitCopy side) x) : x=Sum.inl (r.endpoint side) := by
  obtain ⟨a,b,hab,ha,hb⟩ := split_adj_lift r.erasedSkeleton r.vertex r.splitSide hx
  have ha' : a=r.vertex := by
    have hh := congrArg (collapseVertex r.vertex) ha
    rw [collapse_splitEnd] at hh
    cases side <;> exact hh
  subst a
  have hsite : siteAdj (B+I) fs r.vertex b :=
    (show (siteGraph (B+I) fs).Adj r.vertex b ∧ _ from
      (SimpleGraph.deleteEdges_adj.mp hab)).1
  have hside : r.splitSide b=side := by
    cases side <;> cases hs : r.splitSide b <;> simp_all [splitEnd,splitCopy]
  have hbe : b=r.endpoint side := r.empty_local_side side hbd b hsite hside
  subst b
  have hh : splitEnd r.vertex r.splitSide (r.endpoint side) r.vertex=
      Sum.inl (r.endpoint side) := by
    simp [splitEnd,r.endpoint_ne_vertex side]
  exact hb.symm.trans hh

theorem endpoint_componentSide (side : Bool) :
    r.componentSide (Sum.inl (r.endpoint side))=side := by
  cases side
  · exact r.componentSide_left
  · exact r.componentSide_right

theorem copy_componentSide (side : Bool) : r.componentSide (r.splitCopy side)=side := by
  cases side
  · exact r.componentSide_copy_left
  · exact r.componentSide_copy_right

theorem empty_side_vertices (side : Bool)
    (hbd : boundaryPair B (r.endpoint side).val r.vertex.val)
    (x : Fin (B+I) ⊕ Unit) :
    r.componentSide x=side ↔ x=Sum.inl (r.endpoint side) ∨ x=r.splitCopy side := by
  constructor
  · intro hx
    have hr := (r.componentSide_reachable_iff (Sum.inl (r.endpoint side)) x).1
      ((r.endpoint_componentSide side).trans hx.symm)
    exact reachable_in_pair r.splitSkeleton (Sum.inl (r.endpoint side))
      (r.splitCopy side) (r.split_endpoint_neighbor side hbd)
      (r.split_copy_neighbor side hbd) hr
  · rintro (rfl | rfl)
    · exact r.endpoint_componentSide side
    · exact r.copy_componentSide side

theorem empty_side_faces (side : Bool)
    (hbd : boundaryPair B (r.endpoint side).val r.vertex.val) :
    r.facePartition side=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨hfr,hfs⟩ := (r.mem_facePartition side f).1 hf
  let t := (D.triangle f).split r.vertex r.splitSide
  have hsub : t.vertices ⊆ {Sum.inl (r.endpoint side),r.splitCopy side} := by
    intro x hx
    have hc := (r.split_face_side f hfr x hx).trans hfs
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (r.empty_side_vertices side hbd x).1 hc
  have hle := Finset.card_le_card hsub
  have hthree := t.card_vertices r.splitSkeleton (r.split_valid f hfr)
  have htwo : ({Sum.inl (r.endpoint side),r.splitCopy side} :
      Finset (Fin (B+I) ⊕ Unit)).card ≤ 2 := by
    by_cases he : Sum.inl (r.endpoint side)=r.splitCopy side <;> simp [he]
  omega

theorem empty_side_no_interior (side : Bool)
    (hbd : boundaryPair B (r.endpoint side).val r.vertex.val) (i : Fin I) :
    r.componentSide (Sum.inl (⟨B+i.val,by omega⟩ : Fin (B+I))) ≠ side := by
  intro hi
  obtain he | he := (r.empty_side_vertices side hbd _).1 hi
  · have hv := congrArg (fun x => (collapseVertex r.vertex x).val) he
    have hp := r.endpoint_lt side
    simp only [collapseVertex,Sum.elim_inl] at hv
    dsimp only [id] at hv
    omega
  · have hv := congrArg (fun x => (collapseVertex r.vertex x).val) he
    have hp := r.vertex_lt
    cases side <;> simp only [splitCopy,Bool.false_eq_true,ite_false,ite_true,
      collapseVertex,Sum.elim_inl,Sum.elim_inr] at hv <;> dsimp only [id] at hv <;> omega

theorem left_empty (hk : r.vertex.val=1) :
    r.facePartition false=∅ ∧ r.interiorPartition=∅ := by
  have hB := D.boundary_ge_three
  have hbd : boundaryPair B (r.endpoint false).val r.vertex.val := by
    change boundaryPair B 0 r.vertex.val
    rw [hk]
    refine ⟨by omega,by omega,Or.inl ?_⟩
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨r.empty_side_faces false hbd,?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact r.empty_side_no_interior false hbd i ((r.interiorPartition_mem i).1 hi)

theorem right_empty (hk : r.vertex.val=B-2) :
    r.facePartition true=∅ ∧ r.interiorPartition=Finset.univ := by
  have hB := D.boundary_ge_three
  have hbd : boundaryPair B (r.endpoint true).val r.vertex.val := by
    change boundaryPair B (B-1) r.vertex.val
    rw [hk]
    refine ⟨by omega,by omega,Or.inr ?_⟩
    rw [show B-2+1=B-1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨r.empty_side_faces true hbd,?_⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro i
  apply (r.interiorPartition_mem i).2
  have hn := r.empty_side_no_interior true hbd i
  cases he : r.componentSide (Sum.inl (⟨B+i.val,by omega⟩ : Fin (B+I))) <;> simp_all

theorem left_empty_card (hk : r.vertex.val=1) : r.interiorPartition.card=0 := by
  rw [(r.left_empty hk).2]
  rfl

theorem right_empty_card (hk : r.vertex.val=B-2) : I-r.interiorPartition.card=0 := by
  simp only [(r.right_empty hk).2,Finset.card_univ,Fintype.card_fin,Nat.sub_self]

end BoundaryRoot
end
end DiskCovering.N12.Lower.Classification
