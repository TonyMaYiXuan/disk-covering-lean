module

public import DiskCovering.Geometry.FiniteComplex.FiniteLink
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Connectivity under the local deletions in root-face removal

These are finite graph theorems, independent of disk geometry.  A deleted
leaf is collapsed to its unique neighbor.  A deleted edge of a connected
two-regular graph is handled by parity: after deletion its two endpoints
are the only odd-degree vertices, so they still lie in the same component.
-/

namespace DiskCovering.N30.Lower.Geometry.FiniteGraphDeletion

open scoped Classical

theorem reachable_map {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hstep : ∀ x y, G.Adj x y → H.Reachable (f x) (f y))
    {x y : V} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hbc hadj ih =>
      exact ih.trans ((SimpleGraph.reachable_iff_reflTransGen (f b) (f c)).1
        (hstep b c hadj))

theorem connected_of_surjective_reachable_map {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hs : Function.Surjective f)
    (hstep : ∀ x y, G.Adj x y → H.Reachable (f x) (f y))
    (hc : G.Connected) : H.Connected := by
  obtain ⟨x⟩ := hc.nonempty
  let _ : Nonempty W := ⟨f x⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨y,rfl⟩ := hs b
  exact reachable_map G H f hstep (hc.preconnected x y)

/-- An incidence path lifts to a path between incident objects.  This is
used to lift paths in the link of a vertex to paths of triangular faces.
The object graph may also contain objects outside this incidence star. -/
theorem connected_incidence_reachable {V F : Type*}
    (G : SimpleGraph V) (H : SimpleGraph F) (P : V → F → Prop)
    (hc : G.Connected) (hex : ∀ v, ∃ f, P v f)
    (hpair : ∀ v f g, P v f → P v g → H.Reachable f g)
    (hedge : ∀ u v, G.Adj u v → ∃ f, P u f ∧ P v f)
    {f g : F} (hf : ∃ v, P v f) (hg : ∃ v, P v g) : H.Reachable f g := by
  classical
  let q : V → F := fun v => Classical.choose (hex v)
  have hq (v : V) : P v (q v) := Classical.choose_spec (hex v)
  have hstep (u v : V) (huv : G.Adj u v) : H.Reachable (q u) (q v) := by
    obtain ⟨k,huk,hvk⟩ := hedge u v huv
    exact (hpair u (q u) k (hq u) huk).trans (hpair v k (q v) hvk (hq v))
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact (hpair u f (q u) hu (hq u)).trans
    ((reachable_map G H q hstep (hc.preconnected u v)).trans
      (hpair v (q v) g (hq v) hv))

/-- Delete a vertex once every original incident edge has a replacement
path in the remaining graph.  This records actual replacement paths,
rather than assuming the desired connectedness of the deletion. -/
theorem connected_delete_vertex_of_neighbors_reachable {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (a : V)
    (b : {x : V // x ≠ a})
    (hneighbor : ∀ x, G.Adj a x → ∀ hx : x ≠ a,
      (G.induce {y : V | y ≠ a}).Reachable b ⟨x,hx⟩) :
    (G.induce {y : V | y ≠ a}).Connected := by
  classical
  let H := G.induce {y : V | y ≠ a}
  let f : V → {x : V // x ≠ a} := fun x =>
    if hx : x = a then b else ⟨x,hx⟩
  have hs : Function.Surjective f := by
    intro x
    exact ⟨x.val,by simp [f,x.property]⟩
  apply connected_of_surjective_reachable_map G H f hs ?_ hc
  intro x y hxy
  by_cases hx : x = a
  · subst x
    have hy : y ≠ a := hxy.ne.symm
    simpa only [f,dite_eq_left rfl,dite_eq_right hy] using hneighbor y hxy hy
  · by_cases hy : y = a
    · subst y
      simpa only [f,dite_eq_right hx,dite_eq_left rfl] using (hneighbor x hxy.symm hx).symm
    · have hh : H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
      simpa only [f,dite_eq_right hx,dite_eq_right hy] using hh.reachable

/-- Connected images whose union is the complete target and which have
one connecting path form a connected graph.  The two images need not be
disjoint and the connecting path may have length zero. -/
theorem connected_of_two_images {A B C : Type*}
    (G : SimpleGraph A) (H : SimpleGraph B) (K : SimpleGraph C)
    (f : A → C) (g : B → C) (hG : G.Connected) (hH : H.Connected)
    (hf : ∀ x y, G.Adj x y → K.Reachable (f x) (f y))
    (hg : ∀ x y, H.Adj x y → K.Reachable (g x) (g y))
    (hcover : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (hbridge : ∃ a b, K.Reachable (f a) (g b)) : K.Connected := by
  obtain ⟨a,b,hab⟩ := hbridge
  let _ : Nonempty C := ⟨f a⟩
  have hall (z : C) : K.Reachable (f a) z := by
    rcases hcover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact reachable_map G K f hf (hG.preconnected a x)
    · exact hab.trans (reachable_map H K g hg (hH.preconnected b y))
  refine ⟨?_⟩
  intro x y
  exact (hall x).symm.trans (hall y)

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem unique_neighbor_of_degree_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hd : G.degree a = 1) (hab : G.Adj a b) :
    ∀ x, G.Adj a x → x = b := by
  classical
  have hcard : (G.neighborFinset a).card = 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hd
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hcard
  have hb : b = c := by
    have h := (G.mem_neighborFinset a b).2 hab
    simpa only [hc,Finset.mem_singleton] using h
  intro x hx
  have hxc : x = c := by
    have h := (G.mem_neighborFinset a x).2 hx
    simpa only [hc,Finset.mem_singleton] using h
  exact hxc.trans hb.symm

/-- Removing a degree-one vertex preserves connectedness on all remaining
vertices.  The witness neighbor ensures this remaining graph is nonempty. -/
theorem delete_leaf_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (a b : V) (hd : G.degree a = 1) (hab : G.Adj a b) :
    (G.induce {x : V | x ≠ a}).Connected := by
  classical
  let H := G.induce {x : V | x ≠ a}
  have hba : b ≠ a := hab.ne.symm
  let f : V → {x : V // x ≠ a} := fun x =>
    if hx : x = a then ⟨b,hba⟩ else ⟨x,hx⟩
  have hsurj : Function.Surjective f := by
    intro x
    exact ⟨x.val, by simp [f,x.property]⟩
  apply connected_of_surjective_reachable_map G H f hsurj ?_ hc
  intro x y hxy
  by_cases hx : x = a
  · subst x
    have hy := unique_neighbor_of_degree_one G hd hab y hxy
    subst y
    simpa only [f,dite_eq_left rfl,dite_eq_right hba] using
      (SimpleGraph.Reachable.rfl : H.Reachable ⟨b,hba⟩ ⟨b,hba⟩)
  · by_cases hy : y = a
    · subst y
      have hx' := unique_neighbor_of_degree_one G hd hab x hxy.symm
      subst x
      simpa only [f,dite_eq_right hba,dite_eq_left rfl] using
        (SimpleGraph.Reachable.rfl : H.Reachable ⟨b,hba⟩ ⟨b,hba⟩)
    · have hadj : H.Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
      simpa only [f,dite_eq_right hx,dite_eq_right hy] using hadj.reachable

/-- A finite connected graph of degree two remains connected after deleting
any one of its edges.  No selected cycle listing is assumed. -/
theorem delete_edge_two_regular_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hdegree : ∀ x, G.degree x = 2)
    (a b : V) (hab : G.Adj a b) : (G.deleteEdges {s(a,b)}).Connected := by
  classical
  let H := G.deleteEdges {s(a,b)}
  have habne : a ≠ b := hab.ne
  have hna : H.neighborFinset a = (G.neighborFinset a).erase b := by
    ext x
    rw [H.mem_neighborFinset a x,Finset.mem_erase,G.mem_neighborFinset a x]
    simp only [H,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    simp [habne, and_comm]
  have hnb : H.neighborFinset b = (G.neighborFinset b).erase a := by
    ext x
    rw [H.mem_neighborFinset b x,Finset.mem_erase,G.mem_neighborFinset b x]
    simp only [H,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    simp [Ne.symm habne,and_comm]
  have hnx (x : V) (hxa : x ≠ a) (hxb : x ≠ b) :
      H.neighborFinset x = G.neighborFinset x := by
    ext y
    rw [H.mem_neighborFinset x y,G.mem_neighborFinset x y]
    simp [H,SimpleGraph.deleteEdges_adj,hxa,hxb]
  have hda : H.degree a = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,hna,
      Finset.card_erase_of_mem ((G.mem_neighborFinset a b).2 hab),
      SimpleGraph.card_neighborFinset_eq_degree,hdegree]
  have hdb : H.degree b = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,hnb,
      Finset.card_erase_of_mem ((G.mem_neighborFinset b a).2 hab.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hdegree]
  have hdx (x : V) (hxa : x ≠ a) (hxb : x ≠ b) : H.degree x = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,hnx x hxa hxb,
      SimpleGraph.card_neighborFinset_eq_degree,hdegree]
  have hodd (x : V) (hx : Odd (H.degree x)) : x = a ∨ x = b := by
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr hxb
    rw [hdx x hxa hxb] at hx
    norm_num at hx
  have hreach : H.Reachable a b := DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd H a b
    (by rw [hda]; decide) hodd
  apply connected_of_surjective_reachable_map G H id (fun x => ⟨x,rfl⟩) ?_ hc
  intro x y hxy
  by_cases he : s(x,y) = s(a,b)
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hreach
    · exact hreach.symm
  · have hh : H.Adj x y := by
      simp only [H,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
      exact ⟨hxy,he⟩
    exact hh.reachable

end Finite



end DiskCovering.N30.Lower.Geometry.FiniteGraphDeletion
