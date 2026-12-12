module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic

@[expose] public section

/-! A finite free-edge elimination bound, keeping all vertices and all
remaining graph edges after a face is deleted.  This applies equally to a
complex after a vertex is split into link components. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

open SimpleGraph

variable {V F : Type*} [Fintype V] [DecidableEq V] [DecidableEq F]

structure Triangle (V : Type*) where
  a : V
  b : V
  c : V

def Triangle.edges (t : Triangle V) : Finset (Sym2 V) :=
  {s(t.a, t.b), s(t.b, t.c), s(t.c, t.a)}

def Triangle.vertices (t : Triangle V) : Finset V := {t.a, t.b, t.c}

def Triangle.Valid (G : SimpleGraph V) (t : Triangle V) : Prop :=
  G.Adj t.a t.b ∧ G.Adj t.b t.c ∧ G.Adj t.c t.a

omit [Fintype V] [DecidableEq V] in
private theorem triangle_first_edge_not_bridge (G : SimpleGraph V)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    ¬ G.IsBridge s(x, y) := by
  rw [SimpleGraph.isBridge_iff, not_not]
  have hxz : (G.deleteEdges {s(x,y)}).Adj x z := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hzx.symm, ?_⟩
    simp [hxy.ne, hzx.ne, Ne.symm hyz.ne]
  have hzy : (G.deleteEdges {s(x,y)}).Adj z y := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hyz.symm, ?_⟩
    simp [hzx.ne, Ne.symm hyz.ne]
  exact hxz.reachable.trans hzy.reachable

omit [Fintype V] in
private theorem triangle_edge_not_bridge (G : SimpleGraph V) (t : Triangle V)
    (ht : t.Valid G) {e : Sym2 V} (he : e ∈ t.edges) : ¬ G.IsBridge e := by
  rcases ht with ⟨hab, hbc, hca⟩
  simp only [Triangle.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact triangle_first_edge_not_bridge G hab hbc hca
  · exact triangle_first_edge_not_bridge G hbc hca hab
  · exact triangle_first_edge_not_bridge G hca hab hbc

omit [Fintype V] in
theorem Triangle.valid_iff_edges_subset (G : SimpleGraph V) (t : Triangle V) :
    t.Valid G ↔ ∀ e ∈ t.edges, e ∈ G.edgeSet := by
  simp [Triangle.Valid, Triangle.edges, SimpleGraph.mem_edgeSet]

/-- If each nonempty subfamily has an edge occurring in just one of its
triangles, a connected skeleton has at least `V + F - 1` edges. -/
theorem free_triangle_euler_bound (tri : F → Triangle V) (faces : Finset F) :
    (∀ s ⊆ faces, s.Nonempty → ∃ e, (s.filter (fun f => e ∈ (tri f).edges)).card = 1) →
    ∀ G : SimpleGraph V, G.Connected → (∀ f ∈ faces, (tri f).Valid G) →
      Fintype.card V + faces.card ≤ Nat.card G.edgeSet + 1 := by
  classical
  induction faces using Finset.strongInduction with
  | H faces ih =>
    intro hfree G hconn hvalid
    by_cases hne : faces.Nonempty
    · obtain ⟨e, he⟩ := hfree faces (Finset.Subset.rfl) hne
      obtain ⟨f, hf, hunique⟩ := Finset.card_eq_one_iff_existsUnique.mp he
      have hfmem : f ∈ faces := (Finset.mem_filter.mp hf).1
      have hfe : e ∈ (tri f).edges := (Finset.mem_filter.mp hf).2
      have heG : e ∈ G.edgeSet := ((tri f).valid_iff_edges_subset G).mp
        (hvalid f hfmem) e hfe
      have hbridge : ¬ G.IsBridge e := triangle_edge_not_bridge G (tri f) (hvalid f hfmem) hfe
      obtain ⟨u, v⟩ := e
      let G' : SimpleGraph V := G.deleteEdges {s(u,v)}
      have hconn' : G'.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hbridge
      have hvalid' : ∀ g ∈ faces.erase f, (tri g).Valid G' := by
        intro g hg
        apply ((tri g).valid_iff_edges_subset G').mpr
        intro q hq
        have hqG : q ∈ G.edgeSet := ((tri g).valid_iff_edges_subset G).mp
          (hvalid g (Finset.mem_erase.mp hg).2) q hq
        have hqne : q ≠ s(u,v) := by
          intro hqeq
          have hgin : g ∈ faces.filter (fun g => s(u,v) ∈ (tri g).edges) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hg).2, hqeq ▸ hq⟩
          exact (Finset.mem_erase.mp hg).1 (hunique g hgin)
        simpa [G', SimpleGraph.edgeSet_deleteEdges] using And.intro hqG hqne
      have hfree' : ∀ s ⊆ faces.erase f, s.Nonempty →
          ∃ e, (s.filter (fun f => e ∈ (tri f).edges)).card = 1 := by
        intro s hs
        exact hfree s (hs.trans (Finset.erase_subset f faces))
      have hind := ih (faces.erase f) (Finset.erase_ssubset hfmem)
        hfree' G' hconn' hvalid'
      have hcard : Nat.card G'.edgeSet + 1 = Nat.card G.edgeSet := by
        simp only [Nat.card_coe_set_eq]
        change (G.deleteEdges {s(u,v)}).edgeSet.ncard + 1 = G.edgeSet.ncard
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact Set.ncard_sdiff_singleton_add_one heG
      rw [Finset.card_erase_of_mem hfmem] at hind
      omega
    · have hfaces : faces = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst faces
      have h := hconn.card_vert_le_card_edgeSet_add_one
      simpa [Nat.card_eq_fintype_card] using h

end DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
