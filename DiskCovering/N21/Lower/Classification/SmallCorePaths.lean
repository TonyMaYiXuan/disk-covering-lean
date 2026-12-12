module

public import DiskCovering.N21.Lower.Classification.SmallCorePathsFinite

@[expose] public section

/-!
Finite deletion paths in the only core sizes left by the actual capacity
bounds.  The input is a cycle of length 6, 7 or 8, optionally with one extra
vertex joined to two different cycle vertices.  Every edge in the route is
checked, and the semantic theorem transports the whole route through one
map into the original physical adjacency graph.
-/

namespace DiskCovering.N21.Lower.Classification.SmallCorePaths

open Relation SimpleGraph


theorem checked_route (k : ℕ) (extra : Bool) (a b s x y : ℕ)
    (h : Scope k extra a b s x y) : routeCheck k extra a b s x y=true := by
  have hk : k<9 := by rcases h.1 with h | h | h <;> omega
  have bound (t : ℕ) (ht : active k extra t=true) : t<9 := by
    have ht' : t<k ∨ (extra=true ∧ t=k) := by simpa [active] using ht
    rcases ht' with ht | ⟨_,rfl⟩ <;> omega
  have ha : a < k := h.2.1
  have hb : b < k := h.2.2.1
  exact check_sound actual_check ⟨k,hk⟩ extra ⟨a,by omega⟩ ⟨b,by omega⟩
    ⟨s,bound s h.2.2.2.2.1⟩ ⟨x,bound x h.2.2.2.2.2.1⟩
    ⟨y,bound y h.2.2.2.2.2.2.1⟩ h

section Sound

variable {V : Type*}

/-- A checked list gives an actual graph walk.  The support conclusion
retains every label, so deletion and membership survive transportation. -/
theorem walk_of_chain (G : SimpleGraph V) (label : ℕ→V)
    (adj : ℕ→ℕ→Bool)
    (hadj : ∀ u v, adj u v=true → G.Adj (label u) (label v)) :
    ∀ (r : List ℕ) (x y : ℕ), chainCheck adj r=true →
      r.head?=some x → r.getLast?=some y →
      ∃ p : G.Walk (label x) (label y),
        ∀ v∈p.support, ∃ t∈r, label t=v := by
  intro r
  induction r with
  | nil =>
    intro x y hc hx hy
    simp at hx
  | cons u tail ih =>
    intro x y hc hx hy
    have hux : u=x := by simpa using hx
    subst x
    cases tail with
    | nil =>
      have huy : u=y := by simpa using hy
      subst y
      refine ⟨.nil,?_⟩
      intro v hv
      have hv' : v=label u := by simpa using hv
      exact ⟨u,by simp,hv'.symm⟩
    | cons t rest =>
      have hh : adj u t=true ∧ chainCheck adj (t::rest)=true := by
        simpa [chainCheck] using hc
      have hlast : (t::rest).getLast?=some y := by simpa using hy
      obtain ⟨p,hp⟩ := ih t y hh.2 rfl hlast
      refine ⟨.cons (hadj u t hh.1) p,?_⟩
      intro v hv
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨u,by simp,rfl⟩
      · obtain ⟨z,hz,hzv⟩ := hp v hv
        exact ⟨z,List.mem_cons_of_mem _ hz,hzv⟩

theorem route_sound (G : SimpleGraph V) (label : ℕ→V)
    (k : ℕ) (extra : Bool) (a b s x y : ℕ)
    (h : Scope k extra a b s x y)
    (hadj : ∀ u v, adjacent k extra a b u v=true →
      G.Adj (label u) (label v)) :
    ∃ p : G.Walk (label x) (label y),
      ∀ v∈p.support, ∃ t, active k extra t=true ∧ t≠s ∧ label t=v := by
  have hc := checked_route k extra a b s x y h
  have hh : (route k extra a b s x y).head?=some x ∧
      (route k extra a b s x y).getLast?=some y ∧
      (∀ t∈route k extra a b s x y, active k extra t=true ∧ t≠s) ∧
      chainCheck (adjacent k extra a b) (route k extra a b s x y)=true := by
    simpa [routeCheck,Bool.and_eq_true,List.all_eq_true, and_assoc] using hc
  obtain ⟨p,hp⟩ := walk_of_chain G label (adjacent k extra a b) hadj
    (route k extra a b s x y) x y hh.2.2.2 hh.1 hh.2.1
  refine ⟨p,?_⟩
  intro v hv
  obtain ⟨t,ht,htv⟩ := hp v hv
  exact ⟨t,(hh.2.2.1 t ht).1,(hh.2.2.1 t ht).2,htv⟩

end Sound
end DiskCovering.N21.Lower.Classification.SmallCorePaths
