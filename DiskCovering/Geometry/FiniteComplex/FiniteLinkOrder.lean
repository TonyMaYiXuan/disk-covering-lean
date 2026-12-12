module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Tactic

@[expose] public section

/-! Ordered paths and cycles for finite connected graphs with link degrees. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a connected finite graph whose only degree-one vertices are `a,b`
and all other vertices have degree two, any simple `a`–`b` path spans the
graph and has every edge of the graph. -/
theorem path_spans_of_endpoint_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : a ≠ b) (hconn : G.Connected)
    (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hinner : ∀ x, x ≠ a → x ≠ b → G.degree x = 2)
    (p : G.Walk a b) (hp : p.IsPath) :
    p.toSubgraph.verts = Set.univ ∧ p.toSubgraph.spanningCoe = G := by
  classical
  have hnp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hab
  have hcount (x : V) (hx : x ∈ p.support) :
      (p.toSubgraph.neighborSet x).ncard = G.degree x := by
    by_cases hxa : x = a
    · subst x
      rw [hp.neighborSet_toSubgraph_startpoint hnp, ha]
      simp
    · by_cases hxb : x = b
      · subst x
        rw [hp.neighborSet_toSubgraph_endpoint hnp, hb]
        simp
      · obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
        have hi0 : i ≠ 0 := by
          intro h
          subst i
          have : a = x := by simpa using hi
          exact hxa this.symm
        have hilt : i < p.length := by
          by_contra h
          have hie : i = p.length := by omega
          subst i
          have : b = x := by simpa using hi
          exact hxb this.symm
        have hd := hinner x hxa hxb
        rw [← hi] at hd
        rw [← hi, hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt, hd]
  have hfull (x : V) (hx : x ∈ p.support) :
      p.toSubgraph.neighborSet x = G.neighborSet x := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    have hdegree : (G.neighborSet x).ncard = G.degree x := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    rw [hdegree, hcount x hx]
  have hclosed : ∀ x ∈ p.toSubgraph.verts, ∀ y, G.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    have hx' : x ∈ p.support := p.mem_verts_toSubgraph.mp hx
    apply (p.toSubgraph.mem_neighborSet x y).mp
    rw [hfull x hx']
    exact (G.mem_neighborSet x y).mpr hxy
  obtain ⟨c, hc⟩ := p.toSubgraph_connected.exists_verts_eq_connectedComponentSupp hclosed
  have hc_all : c.supp = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have ha' : a ∈ c.supp := by
      rw [← hc]
      exact p.start_mem_verts_toSubgraph
    change G.connectedComponentMk x = c at ⊢
    change G.connectedComponentMk a = c at ha'
    exact (SimpleGraph.ConnectedComponent.sound (hconn.preconnected x a)).trans ha'
  have hverts : p.toSubgraph.verts = Set.univ := hc.trans hc_all
  refine ⟨hverts, ?_⟩
  ext x y
  constructor
  · exact fun h => h.adj_sub
  · intro hxy
    apply hclosed x ?_ y hxy
    rw [hverts]
    simp

/-- The endpoint path exists by connectedness and lists each vertex once. -/
theorem exists_spanning_path_of_endpoint_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : a ≠ b) (hconn : G.Connected)
    (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hinner : ∀ x, x ≠ a → x ≠ b → G.degree x = 2) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.toSubgraph.verts = Set.univ ∧
      p.toSubgraph.spanningCoe = G := by
  obtain ⟨p,hp⟩ := hconn.exists_isPath a b
  exact ⟨p, hp, path_spans_of_endpoint_degrees G a b hab hconn ha hb hinner p hp⟩

omit [DecidableEq V] in
/-- A finite connected two-regular graph is exactly one simple spanning
cycle.  The cycle and its original edge set are retained for the caller. -/
theorem exists_spanning_cycle_of_degree_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdegree : ∀ x, G.degree x = 2) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph.verts = Set.univ ∧
      p.toSubgraph.spanningCoe = G := by
  classical
  have hcard (x : V) : (G.neighborSet x).ncard = G.degree x := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  have hcycles : G.IsCycles := by
    intro x _
    rw [hcard, hdegree]
  obtain ⟨v⟩ := hconn.nonempty
  have hneighbor : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hcard, hdegree]
    decide
  obtain ⟨p, hp, hpverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (by rfl) hneighbor
  have hcomp : (G.connectedComponentMk v).supp = Set.univ := by
    ext x
    simp [SimpleGraph.ConnectedComponent.supp, SimpleGraph.ConnectedComponent.eq,
      hconn.preconnected x v]
  rw [hcomp] at hpverts
  have hfull (x : V) : p.toSubgraph.neighborSet x = G.neighborSet x := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    have hx : x ∈ p.support := p.mem_verts_toSubgraph.mp (by
      rw [hpverts]
      simp)
    rw [hcard, hdegree, hp.ncard_neighborSet_toSubgraph_eq_two hx]
  refine ⟨v,p,hp,hpverts,?_⟩
  ext x y
  constructor
  · exact fun h => h.adj_sub
  · intro hxy
    apply (p.toSubgraph.mem_neighborSet x y).mp
    rw [hfull x]
    exact (G.mem_neighborSet x y).mpr hxy

end DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder
