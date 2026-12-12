module

public import DiskCovering.N12.Lower.Classification.InteriorErase

@[expose] public section

/-!
# Links of the literal interior-root deletion

The remaining skeleton loses exactly the old boundary root edge.  This
identification transports the three local graph deletions to the actual
links computed from the remaining faces; every other link is unchanged.
-/

namespace DiskCovering.N12.Lower.Classification

open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion

open scoped Classical

noncomputable section

namespace InteriorRoot

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {h : LegalDisk B I fs}
  (r : InteriorRoot h)

def RootPair (_r : InteriorRoot h) (u v : Fin (B+I)) : Prop :=
  (u = h.rootLeft ∧ v = h.rootRight) ∨ (u = h.rootRight ∧ v = h.rootLeft)

def remainingSiteAdj (u v : Fin (B+I)) : Prop :=
  u ≠ v ∧ ∃ k : r.RemainingFace,
    containsVertex fs k.val u.val ∧ containsVertex fs k.val v.val

def remainingSiteGraph : SimpleGraph (Fin (B+I)) where
  Adj := r.remainingSiteAdj
  symm := ⟨by
    rintro u v ⟨hne,k,hu,hv⟩
    exact ⟨hne.symm,k,hv,hu⟩⟩
  loopless := ⟨by intro u hu; exact hu.1 rfl⟩

def remainingLinkGraph (v : Fin (B+I)) :
    SimpleGraph {u : Fin (B+I) // r.remainingSiteAdj v u} where
  Adj a b := a ≠ b ∧ ∃ k : r.RemainingFace,
    containsVertex fs k.val v.val ∧ containsVertex fs k.val a.val.val ∧
      containsVertex fs k.val b.val.val
  symm := ⟨by
    rintro a b ⟨hne,k,hv,ha,hb⟩
    exact ⟨hne.symm,k,hv,hb,ha⟩⟩
  loopless := ⟨by intro a ha; exact ha.1 rfl⟩

theorem root_pair_or_vertex {u v : Fin (B+I)} (hne : u ≠ v)
    (hu : containsVertex fs r.face u.val) (hv : containsVertex fs r.face v.val) :
    r.RootPair u v ∨ u = r.vertex ∨ v = r.vertex := by
  rcases (r.root_contains_iff u).1 hu with rfl | rfl | rfl <;>
    rcases (r.root_contains_iff v).1 hv with rfl | rfl | rfl <;>
    simp_all [RootPair]

theorem root_triangle_forces_lost_edge {x y z : Fin (B+I)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : containsVertex fs r.face x.val) (hy : containsVertex fs r.face y.val)
    (hz : containsVertex fs r.face z.val) :
    x = r.vertex ∨ r.RootPair x y ∨ r.RootPair x z := by
  rcases (r.root_contains_iff x).1 hx with rfl | rfl | rfl <;>
    rcases (r.root_contains_iff y).1 hy with rfl | rfl | rfl <;>
    rcases (r.root_contains_iff z).1 hz with rfl | rfl | rfl <;>
    simp_all [RootPair]

/-- The deleted root edge is the only skeleton edge lost by deleting its
unique incident face.  Every other root-face edge retains its second face. -/
theorem remainingSiteAdj_iff (u v : Fin (B+I)) :
    r.remainingSiteAdj u v ↔ siteAdj (B+I) fs u v ∧ ¬ r.RootPair u v := by
  constructor
  · rintro ⟨hne,k,hu,hv⟩
    refine ⟨⟨hne,k.val,hu,hv⟩,?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact k.property (r.root_pair_unique k.val hu hv)
    · exact k.property (r.root_pair_unique k.val hv hu)
  · rintro ⟨⟨hne,k,hu,hv⟩,hroot⟩
    by_cases hkr : k = r.face
    · subst k
      rcases r.root_pair_or_vertex hne hu hv with hp | hu' | hv'
      · exact False.elim (hroot hp)
      · subst u
        obtain ⟨j,hjv,hju⟩ := r.remaining_vertex_neighbor ⟨v,hne,r.face,hu,hv⟩
        exact ⟨hne,j,hjv,hju⟩
      · subst v
        obtain ⟨j,hjv,hju⟩ := r.remaining_vertex_neighbor ⟨u,hne.symm,r.face,hv,hu⟩
        exact ⟨hne,j,hju,hjv⟩
    · exact ⟨hne,⟨k,hkr⟩,hu,hv⟩

theorem remaining_all_vertices (x : Fin (B+I)) :
    ∃ k : r.RemainingFace, containsVertex fs k.val x.val := by
  obtain ⟨k,hk⟩ := h.all_vertices x
  by_cases hkr : k = r.face
  · subst k
    rcases (r.root_contains_iff x).1 hk with rfl | rfl | rfl
    · obtain ⟨j,hjv,hjl⟩ := r.remaining_vertex_neighbor r.leftAtVertex
      exact ⟨j,hjl⟩
    · obtain ⟨j,hjv,hjr⟩ := r.remaining_vertex_neighbor r.rightAtVertex
      exact ⟨j,hjr⟩
    · obtain ⟨j,hjv,hjl⟩ := r.remaining_vertex_neighbor r.leftAtVertex
      exact ⟨j,hjv⟩
  · exact ⟨⟨k,hkr⟩,hk⟩

theorem remaining_neighbor_at_vertex
    (a : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u}) :
    r.remainingSiteAdj r.vertex a.val := by
  obtain ⟨k,hv,ha⟩ := r.remaining_vertex_neighbor a
  exact ⟨a.property.1,k,hv,ha⟩

theorem remaining_link_at_vertex_connected :
    (r.remainingLinkGraph r.vertex).Connected := by
  let G := (linkGraph (B+I) fs r.vertex).deleteEdges
    {s(r.leftAtVertex,r.rightAtVertex)}
  let f : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u} →
      {u : Fin (B+I) // r.remainingSiteAdj r.vertex u} :=
    fun a => ⟨a.val,r.remaining_neighbor_at_vertex a⟩
  have hs : Function.Surjective f := by
    intro a
    let b : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u} :=
      ⟨a.val,((r.remainingSiteAdj_iff r.vertex a.val).1 a.property).1⟩
    exact ⟨b,Subtype.ext rfl⟩
  apply connected_of_surjective_reachable_map G (r.remainingLinkGraph r.vertex)
    f hs ?_ r.interior_link_delete_connected
  intro a b hab
  obtain ⟨k,hv,ha,hb⟩ := r.deleted_link_witness a b hab
  have hne : a ≠ b := hab.ne
  have hh : (r.remainingLinkGraph r.vertex).Adj (f a) (f b) := by
    refine ⟨?_,k,hv,ha,hb⟩
    intro heq
    have he : a.val = b.val := congrArg
      (fun c : {u : Fin (B+I) // r.remainingSiteAdj r.vertex u} => c.val) heq
    exact hne (Subtype.ext he)
  exact hh.reachable

theorem remaining_link_witness_of_not_vertex (x : Fin (B+I))
    (hx : x ≠ r.vertex)
    (a b : {u : Fin (B+I) // siteAdj (B+I) fs x u})
    (ha : r.remainingSiteAdj x a.val) (hb : r.remainingSiteAdj x b.val)
    (hab : (linkGraph (B+I) fs x).Adj a b) :
    ∃ k : r.RemainingFace, containsVertex fs k.val x.val ∧
      containsVertex fs k.val a.val.val ∧ containsVertex fs k.val b.val.val := by
  obtain ⟨hne,k,hkx,hka,hkb⟩ := hab
  have hkr : k ≠ r.face := by
    intro hkr
    subst k
    have hab' : a.val ≠ b.val := fun heq => hne (Subtype.ext heq)
    rcases r.root_triangle_forces_lost_edge a.property.1 b.property.1 hab'
      hkx hka hkb with heq | hp | hp
    · exact hx heq
    · exact ((r.remainingSiteAdj_iff x a.val).1 ha).2 hp
    · exact ((r.remainingSiteAdj_iff x b.val).1 hb).2 hp
  exact ⟨⟨k,hkr⟩,hkx,hka,hkb⟩

/-- At a site other than the newly exposed vertex, restricting the old
link to the surviving neighbors is exactly the actual remaining link. -/
theorem remaining_link_connected_of_not_vertex (x : Fin (B+I))
    (hx : x ≠ r.vertex)
    (hc : ((linkGraph (B+I) fs x).induce
      {a | ¬ r.RootPair x a.val}).Connected) :
    (r.remainingLinkGraph x).Connected := by
  let G := (linkGraph (B+I) fs x).induce {a | ¬ r.RootPair x a.val}
  let f : {a : {u : Fin (B+I) // siteAdj (B+I) fs x u} // ¬ r.RootPair x a.val} →
      {u : Fin (B+I) // r.remainingSiteAdj x u} := fun a =>
    ⟨a.val.val,(r.remainingSiteAdj_iff x a.val.val).2 ⟨a.val.property,a.property⟩⟩
  have hs : Function.Surjective f := by
    intro a
    have hp := (r.remainingSiteAdj_iff x a.val).1 a.property
    exact ⟨⟨⟨a.val,hp.1⟩,hp.2⟩,Subtype.ext rfl⟩
  apply connected_of_surjective_reachable_map G (r.remainingLinkGraph x) f hs ?_ hc
  intro a b hab
  obtain ⟨k,hxk,hak,hbk⟩ := r.remaining_link_witness_of_not_vertex x hx a.val b.val
    (f a).property (f b).property hab
  have hh : (r.remainingLinkGraph x).Adj (f a) (f b) := by
    refine ⟨?_,k,hxk,hak,hbk⟩
    intro heq
    have he : a.val.val = b.val.val := congrArg
      (fun c : {u : Fin (B+I) // r.remainingSiteAdj x u} => c.val) heq
    exact hab.ne (Subtype.ext (Subtype.ext he))
  exact hh.reachable

theorem rootPair_left_iff
    (a : {u : Fin (B+I) // siteAdj (B+I) fs h.rootLeft u}) :
    ¬ r.RootPair h.rootLeft a.val ↔ a ≠ r.rightAtLeft := by
  constructor
  · intro hn heq
    exact hn (Or.inl ⟨rfl,congrArg Subtype.val heq⟩)
  · intro hn hp
    rcases hp with ⟨_,ha⟩ | ⟨hl,_⟩
    · exact hn (Subtype.ext ha)
    · exact h.root_endpoints_ne hl

theorem rootPair_right_iff
    (a : {u : Fin (B+I) // siteAdj (B+I) fs h.rootRight u}) :
    ¬ r.RootPair h.rootRight a.val ↔ a ≠ r.leftAtRight := by
  constructor
  · intro hn heq
    exact hn (Or.inr ⟨rfl,congrArg Subtype.val heq⟩)
  · intro hn hp
    rcases hp with ⟨hr,_⟩ | ⟨_,ha⟩
    · exact h.root_endpoints_ne hr.symm
    · exact hn (Subtype.ext ha)

theorem remaining_link_at_left_connected : (r.remainingLinkGraph h.rootLeft).Connected := by
  apply r.remaining_link_connected_of_not_vertex h.rootLeft r.vertex_ne_left.symm
  have hs : {a : {u : Fin (B+I) // siteAdj (B+I) fs h.rootLeft u} |
      ¬ r.RootPair h.rootLeft a.val} = {a | a ≠ r.rightAtLeft} := by
    ext a
    exact r.rootPair_left_iff a
  rw [hs]
  exact r.left_link_delete_connected

theorem remaining_link_at_right_connected : (r.remainingLinkGraph h.rootRight).Connected := by
  apply r.remaining_link_connected_of_not_vertex h.rootRight r.vertex_ne_right.symm
  have hs : {a : {u : Fin (B+I) // siteAdj (B+I) fs h.rootRight u} |
      ¬ r.RootPair h.rootRight a.val} = {a | a ≠ r.leftAtRight} := by
    ext a
    exact r.rootPair_right_iff a
  rw [hs]
  exact r.right_link_delete_connected

/-- Every actual remaining vertex link is connected.  The proof handles
the exposed vertex, both root endpoints, and all unaffected sites. -/
theorem remaining_links_connected (x : Fin (B+I)) :
    (r.remainingLinkGraph x).Connected := by
  by_cases hxv : x = r.vertex
  · subst x
    exact r.remaining_link_at_vertex_connected
  by_cases hxl : x = h.rootLeft
  · subst x
    exact r.remaining_link_at_left_connected
  by_cases hxr : x = h.rootRight
  · subst x
    exact r.remaining_link_at_right_connected
  apply r.remaining_link_connected_of_not_vertex x hxv
  let G := linkGraph (B+I) fs x
  let H := G.induce {a | ¬ r.RootPair x a.val}
  have hp (a : {u : Fin (B+I) // siteAdj (B+I) fs x u}) : ¬ r.RootPair x a.val := by
    rintro (⟨hl,_⟩ | ⟨hr,_⟩)
    · exact hxl hl
    · exact hxr hr
  let f : {u : Fin (B+I) // siteAdj (B+I) fs x u} →
      {a : {u : Fin (B+I) // siteAdj (B+I) fs x u} // ¬ r.RootPair x a.val} :=
    fun a => ⟨a,hp a⟩
  have hs : Function.Surjective f := fun a => ⟨a.val,Subtype.ext rfl⟩
  apply connected_of_surjective_reachable_map G H f hs ?_ (h.links_connected x)
  intro a b hab
  have hh : H.Adj (f a) (f b) := hab
  exact hh.reachable

end InteriorRoot


end
end DiskCovering.N12.Lower.Classification
