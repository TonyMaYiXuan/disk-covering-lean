module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder

@[expose] public section

/-! Convert spanning walks into the literal neighbor lists and pair lists
used by a geometric link interface. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder

open SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def closingPair (xs : List V) : List (V × V) :=
  match xs.head?, xs.getLast? with
  | some first, some last => [(last, first)]
  | _, _ => []

def cyclePairs (xs : List V) : List (V × V) :=
  xs.zip xs.tail ++ closingPair xs

omit [Fintype V] [DecidableEq V] in
private theorem zip_edges_append_last : ∀ (xs : List V) (z : V) (h : xs ≠ []),
    List.zipWith (s(·,·)) (xs ++ [z]) (xs ++ [z]).tail =
      List.zipWith (s(·,·)) xs xs.tail ++ [s(xs.getLast h,z)] := by
  intro xs
  induction xs with
  | nil => intro z h; exact False.elim (h rfl)
  | cons a xs ih =>
    intro z h
    cases xs with
    | nil => simp
    | cons b xs =>
      simpa using congrArg (List.cons s(a,b)) (ih z (by simp))

/-- The boundary path has precisely the requested endpoints and preserves
the graph's exact edge set as consecutive unordered pairs. -/
theorem exists_ordered_path_of_endpoint_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : a ≠ b) (hconn : G.Connected)
    (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hinner : ∀ x, x ≠ a → x ≠ b → G.degree x = 2) :
    ∃ xs : List V, xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some a ∧ xs.getLast? = some b ∧
      (∀ x, x ∈ xs) ∧
      ∀ x y, G.Adj x y ↔ s(x,y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2)) := by
  obtain ⟨p,hp,hverts,hedges⟩ :=
    exists_spanning_path_of_endpoint_degrees G a b hab hconn ha hb hinner
  refine ⟨p.support,hp.support_nodup, ?_, ?_, ?_, ?_, ?_⟩
  · have hpositive := (SimpleGraph.Walk.not_nil_iff_lt_length).mp
      (SimpleGraph.Walk.not_nil_of_ne hab : ¬ p.Nil)
    rw [p.length_support]
    omega
  · rw [List.head?_eq_some_head (p.support_ne_nil)]
    simp
  · rw [List.getLast?_eq_some_getLast (p.support_ne_nil)]
    simp
  · intro x
    apply p.mem_verts_toSubgraph.mp
    rw [hverts]
    trivial
  · intro x y
    have hG : G.Adj x y ↔ p.toSubgraph.Adj x y := by
      change G.Adj x y ↔ p.toSubgraph.spanningCoe.Adj x y
      rw [hedges]
    rw [hG, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges,
      SimpleGraph.Walk.edges_eq_zipWith_support, List.map_zip_eq_zipWith]
    rfl

omit [DecidableEq V] in
/-- The interior list has no repeated starting vertex; adding its explicit
last-to-first pair recovers exactly the original graph edges. -/
theorem exists_ordered_cycle_of_degree_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdegree : ∀ x, G.degree x = 2) :
    ∃ xs : List V, xs.Nodup ∧ 3 ≤ xs.length ∧ (∀ x, x ∈ xs) ∧
      ∀ x y, G.Adj x y ↔ s(x,y) ∈ (cyclePairs xs).map (fun ab => s(ab.1,ab.2)) := by
  obtain ⟨v,p,hp,hverts,hedges⟩ := exists_spanning_cycle_of_degree_two G hconn hdegree
  let xs := p.dropLast.support
  have hne : xs ≠ [] := p.dropLast.support_ne_nil
  have hsupp : xs ++ [v] = p.support := p.support_dropLast_concat hp.not_nil
  have hhead : xs.head? = some v := by
    rw [List.head?_eq_some_head hne]
    simp [xs]
  have hv : v ∈ xs := by simp [xs]
  have hlen : xs.length = p.length := by
    change p.dropLast.support.length = p.length
    rw [p.dropLast.length_support, p.length_dropLast]
    have hpos := hp.three_le_length
    omega
  refine ⟨xs, ?_, ?_, ?_, ?_⟩
  · change p.dropLast.support.Nodup
    rw [p.support_dropLast hp.not_nil]
    exact hp.nodup_dropLast_support
  · rw [hlen]
    exact hp.three_le_length
  · intro x
    have hx : x ∈ p.support := p.mem_verts_toSubgraph.mp (by rw [hverts]; trivial)
    rw [← hsupp] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hx
    · exact hv
  · intro x y
    have hG : G.Adj x y ↔ p.toSubgraph.Adj x y := by
      change G.Adj x y ↔ p.toSubgraph.spanningCoe.Adj x y
      rw [hedges]
    rw [hG, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges,
      SimpleGraph.Walk.edges_eq_zipWith_support, ← hsupp,
      zip_edges_append_last xs v hne]
    simp [cyclePairs, closingPair, hhead, List.getLast?_eq_some_getLast hne,
      List.map_zip_eq_zipWith]
    rfl

end
end DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder
