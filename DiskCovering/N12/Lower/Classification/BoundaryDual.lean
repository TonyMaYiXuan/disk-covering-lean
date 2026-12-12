module

public import DiskCovering.N12.Lower.Classification.BoundaryLabels

@[expose] public section

/-! Removing the root face exposes at most one neighboring face on each
of its two surviving sides. Consequently each nonempty actual component
has connected face adjacency. This argument keeps every original face ID. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem delete_vertex_reaches_neighbor {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (a x : V) (hx : x ≠ a) :
    ∃ b : {y : V // y ≠ a}, G.Adj a b.val ∧
      (G.induce {y | y ≠ a}).Reachable b ⟨x,hx⟩ := by
  have hp := hG.preconnected a x
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  revert hx
  induction hp with
  | refl => intro hx; exact False.elim (hx rfl)
  | @tail u v huv hadj ih =>
    intro hv
    by_cases hu : u=a
    · subst u
      exact ⟨⟨v,hv⟩,hadj,SimpleGraph.Reachable.rfl⟩
    · obtain ⟨b,hb,hpath⟩ := ih hu
      have hedge : (G.induce {y | y ≠ a}).Adj ⟨u,hu⟩ ⟨v,hv⟩ := hadj
      exact ⟨b,hb,hpath.trans hedge.reachable⟩

namespace BoundaryRoot
open DiskCovering.Geometry.Basic (length)
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

abbrev RemainingFace := {f : Fin fs.length // f ≠ r.face}

def remainingFaceGraph : SimpleGraph r.RemainingFace := (faceGraph fs).induce {f | f ≠ r.face}
def sideFaceGraph (side : Bool) : SimpleGraph (r.SideFace side) :=
  (faceGraph fs).induce {f | f ∈ r.facePartition side}

theorem root_triangle_edges : (D.triangle r.face).edges =
    {s(D.rootLeft,r.vertex),s(r.vertex,D.rootRight),s(D.rootRight,D.rootLeft)} := by
  have ht : D.triangle r.face = ⟨D.rootLeft,r.vertex,D.rootRight⟩ := by
    change DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.mk _ _ _ = DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.mk _ _ _
    rw [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.mk.injEq]
    exact ⟨Fin.ext (congrArg Face.a r.face_eq),
      Fin.ext (congrArg Face.b r.face_eq),Fin.ext (congrArg Face.c r.face_eq)⟩
  rw [ht]
  rfl

/-- The old boundary edge cannot lead to another face. The two remaining
possibilities are the literal left and right root-face sides. -/
theorem root_neighbor_pair (f : Fin fs.length) (hf : (faceGraph fs).Adj r.face f) :
    (containsVertex fs f D.rootLeft.val ∧ containsVertex fs f r.vertex.val) ∨
    (containsVertex fs f r.vertex.val ∧ containsVertex fs f D.rootRight.val) := by
  have hf' : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f e => e ∈ (D.triangle f).edges)).Adj r.face f := by
    rw [← D.faceGraph_eq_edgeGraph]
    exact hf
  obtain ⟨hne,e,her,hef⟩ := hf'
  rw [r.root_triangle_edges] at her
  simp only [Finset.mem_insert,Finset.mem_singleton] at her
  rcases her with rfl | rfl | rfl
  · exact Or.inl ((D.triangle_edge_iff f D.rootLeft r.vertex r.vertex_ne_left.symm).1 hef)
  · exact Or.inr ((D.triangle_edge_iff f r.vertex D.rootRight r.vertex_ne_right).1 hef)
  · have hh := (D.triangle_edge_iff f D.rootRight D.rootLeft D.root_endpoints_ne.symm).1 hef
    exact False.elim (hne (r.unique_root_face f ⟨hh.2,hh.1⟩).symm)

/-- An edge of the root face has at most one other incident face. -/
theorem root_pair_other_unique (u v : Fin (B+I)) (huv : u ≠ v)
    (hru : containsVertex fs r.face u.val) (hrv : containsVertex fs r.face v.val)
    (f g : Fin fs.length) (hf : f ≠ r.face) (hg : g ≠ r.face)
    (hfu : containsVertex fs f u.val) (hfv : containsVertex fs f v.val)
    (hgu : containsVertex fs g u.val) (hgv : containsVertex fs g v.val) : f=g := by
  by_contra hfg
  let p : Finset (Fin fs.length) := Finset.univ.filter
    (fun j => containsVertex fs j u.val ∧ containsVertex fs j v.val)
  have hs : ({r.face,f,g} : Finset (Fin fs.length)) ⊆ p := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [p,hru,hrv,hfu,hfv,hgu,hgv]
  have hc := Finset.card_le_card hs
  have hp : p.card ≤ 2 := D.pair_count_le_two u v huv
  have ht : ({r.face,f,g} : Finset (Fin fs.length)).card=3 := by
    simp [hfg,Ne.symm hf,Ne.symm hg]
  rw [ht] at hc
  omega

theorem faceSide_of_left (f : Fin fs.length) (hf : f ≠ r.face)
    (hl : containsVertex fs f D.rootLeft.val) : r.faceSide f=false := by
  have hm := (D.triangle f).split_preserves_inl r.vertex r.splitSide r.vertex_ne_left.symm
    ((D.triangle_mem f D.rootLeft).2 hl)
  exact (r.split_face_side f hf (Sum.inl D.rootLeft) hm).symm.trans r.componentSide_left

theorem faceSide_of_right (f : Fin fs.length) (hf : f ≠ r.face)
    (hl : containsVertex fs f D.rootRight.val) : r.faceSide f=true := by
  have hm := (D.triangle f).split_preserves_inl r.vertex r.splitSide r.vertex_ne_right.symm
    ((D.triangle_mem f D.rootRight).2 hl)
  exact (r.split_face_side f hf (Sum.inl D.rootRight) hm).symm.trans r.componentSide_right

theorem root_neighbors_same_side_unique (f g : Fin fs.length)
    (hf : (faceGraph fs).Adj r.face f) (hg : (faceGraph fs).Adj r.face g)
    (hs : r.faceSide f=r.faceSide g) : f=g := by
  have hfr : f ≠ r.face := hf.ne.symm
  have hgr : g ≠ r.face := hg.ne.symm
  have hrl := r.root_contains_left
  have hrv := r.root_contains_vertex
  have hrr := r.root_contains_right
  rcases r.root_neighbor_pair f hf with hfl | hfr'
  · rcases r.root_neighbor_pair g hg with hgl | hgr'
    · exact r.root_pair_other_unique D.rootLeft r.vertex r.vertex_ne_left.symm hrl hrv
        f g hfr hgr hfl.1 hfl.2 hgl.1 hgl.2
    · have hl := r.faceSide_of_left f hfr hfl.1
      have hr := r.faceSide_of_right g hgr hgr'.2
      simp_all
  · rcases r.root_neighbor_pair g hg with hgl | hgr'
    · have hr := r.faceSide_of_right f hfr hfr'.2
      have hl := r.faceSide_of_left g hgr hgl.1
      simp_all
    · exact r.root_pair_other_unique r.vertex D.rootRight r.vertex_ne_right hrv hrr
        f g hfr hgr hfr'.1 hfr'.2 hgr'.1 hgr'.2

theorem remaining_adj_side {f g : r.RemainingFace}
    (hfg : r.remainingFaceGraph.Adj f g) : r.faceSide f.val=r.faceSide g.val := by
  have hg : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f e => e ∈ (D.triangle f).edges)).Adj f.val g.val := by
    rw [← D.faceGraph_eq_edgeGraph]
    exact hfg
  obtain ⟨_,e,hef,heg⟩ := hg
  let q := splitEdge r.vertex r.splitSide e
  have hfe : q ∈ ((D.triangle f.val).split r.vertex r.splitSide).edges := by
    rw [(D.triangle f.val).split_edges r.erasedSkeleton r.vertex r.splitSide
      (r.remaining_triangle_valid f.val f.property) (r.split_compatible f.val f.property)]
    exact Finset.mem_image_of_mem _ hef
  have hge : q ∈ ((D.triangle g.val).split r.vertex r.splitSide).edges := by
    rw [(D.triangle g.val).split_edges r.erasedSkeleton r.vertex r.splitSide
      (r.remaining_triangle_valid g.val g.property) (r.split_compatible g.val g.property)]
    exact Finset.mem_image_of_mem _ heg
  have hfv := ((D.triangle f.val).split r.vertex r.splitSide).edge_endpoint_mem hfe
    (Sym2.out_fst_mem q)
  have hgv := ((D.triangle g.val).split r.vertex r.splitSide).edge_endpoint_mem hge
    (Sym2.out_fst_mem q)
  exact (r.split_face_side f.val f.property q.out.1 hfv).symm.trans
    (r.split_face_side g.val g.property q.out.1 hgv)

theorem remaining_reachable_side {f g : r.RemainingFace}
    (hfg : r.remainingFaceGraph.Reachable f g) : r.faceSide f.val=r.faceSide g.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hfg
  induction hfg with
  | refl => rfl
  | @tail a b hab hadj ih => exact ih.trans (r.remaining_adj_side hadj)

theorem remaining_reachable_lift (side : Bool) {f g : r.RemainingFace}
    (hfg : r.remainingFaceGraph.Reachable f g)
    (hf : r.faceSide f.val=side) (hg : r.faceSide g.val=side) :
    (r.sideFaceGraph side).Reachable
      ⟨f.val,(r.mem_facePartition side f.val).2 ⟨f.property,hf⟩⟩
      ⟨g.val,(r.mem_facePartition side g.val).2 ⟨g.property,hg⟩⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hfg
  revert hg
  induction hfg with
  | refl => intro hg; exact SimpleGraph.Reachable.rfl
  | @tail a b hab hadj ih =>
    intro hb
    have ha : r.faceSide a.val=side := (r.remaining_adj_side hadj).trans hb
    have hh : (r.sideFaceGraph side).Adj
        ⟨a.val,(r.mem_facePartition side a.val).2 ⟨a.property,ha⟩⟩
        ⟨b.val,(r.mem_facePartition side b.val).2 ⟨b.property,hb⟩⟩ := hadj
    exact (ih ha).trans hh.reachable

/-- Each nonempty side has one actual root-neighbor anchor for all of its
faces; hence its induced dual graph is connected. -/
theorem side_faces_connected (side : Bool) (hne : Nonempty (r.SideFace side)) :
    (r.sideFaceGraph side).Connected := by
  obtain ⟨a⟩ := hne
  have ha := (r.mem_facePartition side a.val).1 a.property
  obtain ⟨j,hj,hja⟩ := delete_vertex_reaches_neighbor (faceGraph fs) D.faces_connected
    r.face a.val ha.1
  have hjs : r.faceSide j.val=side := (r.remaining_reachable_side hja).trans ha.2
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨a,?_⟩
  intro b
  have hb := (r.mem_facePartition side b.val).1 b.property
  obtain ⟨k,hk,hkb⟩ := delete_vertex_reaches_neighbor (faceGraph fs) D.faces_connected
    r.face b.val hb.1
  have hks : r.faceSide k.val=side := (r.remaining_reachable_side hkb).trans hb.2
  have hjk : j=k := Subtype.ext
    (r.root_neighbors_same_side_unique j.val k.val hj hk (hjs.trans hks.symm))
  have path : r.remainingFaceGraph.Reachable ⟨a.val,ha.1⟩ ⟨b.val,hb.1⟩ := by
    rw [← hjk] at hkb
    exact hja.symm.trans hkb
  exact r.remaining_reachable_lift side path ha.2 hb.2

end BoundaryRoot
end
end DiskCovering.N12.Lower.Classification
