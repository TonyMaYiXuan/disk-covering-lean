module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card

@[expose] public section

/-! A connected finite graph of maximum degree two with an endpoint is a
single spanning path.  In particular it has exactly two degree-one vertices. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem neighbor_ncard (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.neighborSet x).ncard = G.degree x := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

omit [DecidableEq V] in
theorem degree_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (x y : V) (hxy : x ≠ y) : 0 < G.degree x := by
  obtain ⟨p⟩ := hconn.preconnected x y
  obtain ⟨z, hxz, q, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hxy p
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset x z).mpr hxz⟩

theorem exists_cross_edge (G : SimpleGraph V) (hconn : G.Connected)
    (S : Finset V) {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  by_contra! hn
  have hstep {x y : V} (hx : x ∈ S) (hxy : G.Adj x y) : y ∈ S := by
    by_contra hy
    exact hn x hx y hy hxy
  obtain ⟨p⟩ := hconn.preconnected a b
  have hreach : ∀ {x y : V}, G.Walk x y → x ∈ S → y ∈ S := by
    intro x y q
    induction q with
    | nil => exact id
    | cons h q ih => exact fun hx => ih (hstep hx h)
  exact hb (hreach p ha)

theorem path_spans (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmax : ∀ x, G.degree x ≤ 2)
    (a b : V) (hab : a ≠ b) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (p : G.Walk a b) (hp : p.IsPath) :
    p.toSubgraph.verts = Set.univ ∧ p.toSubgraph.spanningCoe = G := by
  have hnp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hab
  have hcount (x : V) (hx : x ∈ p.support) :
      (p.toSubgraph.neighborSet x).ncard = G.degree x := by
    by_cases hxa : x = a
    · subst x
      rw [hp.neighborSet_toSubgraph_startpoint hnp, ha]
      simp
    by_cases hxb : x = b
    · subst x
      rw [hp.neighborSet_toSubgraph_endpoint hnp, hb]
      simp
    obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hi0 : i ≠ 0 := by
      intro he
      subst i
      exact hxa (by simpa using hi.symm)
    have hilt : i < p.length := by
      by_contra hn
      have he : i = p.length := by omega
      subst i
      exact hxb (by simpa using hi.symm)
    have hc : (p.toSubgraph.neighborSet x).ncard = 2 := by
      rw [← hi]
      exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
    have hle := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x)
    rw [neighbor_ncard G, hc] at hle
    rw [hc]
    exact Nat.le_antisymm hle (hmax x)
  have hfull (x : V) (hx : x ∈ p.support) :
      p.toSubgraph.neighborSet x = G.neighborSet x := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    rw [neighbor_ncard G, hcount x hx]
  have hclosed : ∀ x ∈ p.toSubgraph.verts, ∀ y, G.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    apply (p.toSubgraph.mem_neighborSet x y).mp
    rw [hfull x (p.mem_verts_toSubgraph.mp hx)]
    exact hxy
  obtain ⟨comp, hcomp⟩ := p.toSubgraph_connected.exists_verts_eq_connectedComponentSupp hclosed
  have hcomp_all : comp.supp = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have ha' : a ∈ comp.supp := by
      rw [← hcomp]
      exact p.start_mem_verts_toSubgraph
    change G.connectedComponentMk x = comp
    change G.connectedComponentMk a = comp at ha'
    exact (ConnectedComponent.sound (hconn.preconnected x a)).trans ha'
  have hverts := hcomp.trans hcomp_all
  refine ⟨hverts, ?_⟩
  ext x y
  constructor
  · exact fun hh => hh.adj_sub
  · intro hxy
    exact hclosed x (by rw [hverts]; trivial) y hxy

theorem endpoint_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmax : ∀ x, G.degree x ≤ 2)
    (a : V) (ha : G.degree a = 1) :
    ∃ b, a ≠ b ∧ G.degree b = 1 ∧
      ∀ x, x ≠ a → x ≠ b → G.degree x = 2 := by
  obtain ⟨b, hba, hbodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree a
    (by rw [ha]; decide)
  have hb : G.degree b = 1 := by
    have hm := hmax b
    rcases hbodd with ⟨k, hk⟩
    omega
  obtain ⟨p, hp⟩ := hconn.exists_isPath a b
  have hspan := path_spans G hconn hmax a b hba.symm ha hb p hp
  refine ⟨b, hba.symm, hb, ?_⟩
  intro x hxa hxb
  have hx : x ∈ p.support := p.mem_verts_toSubgraph.mp (by rw [hspan.1]; trivial)
  obtain ⟨i, hi, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    exact hxa (by simpa using hi.symm)
  have hilt : i < p.length := by
    by_contra hn
    have he : i = p.length := by omega
    subst i
    exact hxb (by simpa using hi.symm)
  have hc : (p.toSubgraph.neighborSet x).ncard = 2 := by
    rw [← hi]
    exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
  have he : p.toSubgraph.neighborSet x = G.neighborSet x := by
    ext y
    change p.toSubgraph.spanningCoe.Adj x y ↔ G.Adj x y
    rw [hspan.2]
  rwa [he, neighbor_ncard G] at hc

theorem endpoint_card_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmax : ∀ x, G.degree x ≤ 2)
    (hex : ∃ a, G.degree a = 1) :
    (Finset.univ.filter (fun x => G.degree x = 1)).card = 2 := by
  obtain ⟨a, ha⟩ := hex
  obtain ⟨b, hab, hb, hinner⟩ := endpoint_pair G hconn hmax a ha
  have he : Finset.univ.filter (fun x => G.degree x = 1) = {a, b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      by_cases hxb : x = b
      · exact Or.inr hxb
      have hh := hinner x hxa hxb
      omega
    · rintro (rfl | rfl) <;> assumption
  rw [he]
  simp [hab]

end
end DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree
