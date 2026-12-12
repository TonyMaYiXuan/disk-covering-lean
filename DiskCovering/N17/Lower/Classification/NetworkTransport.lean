module

public import DiskCovering.N17.Lower.Classification.RodSemantics
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame

@[expose] public section

/-! Transport of a real twelve-anchor rod realization along a checked
node map.  A reversed cyclic labelling is implemented by applying a
reflection to *all* real nodes; it does not identify a competitor with its
reflection.  Every rod and every norm is transported by the same isometry.
-/

namespace DiskCovering.N17.Lower.Classification.NetworkTransport
open Geometry.Basic (length sqNorm)

open DiskCovering.N17.Lower.Classification.DirectCertificate Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase

noncomputable section

structure Map where
  cycle : CyclicMap 12
  nodes : List ℕ
  deriving DecidableEq, Repr

def Map.node (m : Map) (i : ℕ) : ℕ := m.nodes[i]?.getD 49

/-- The rod map is one-way when a shared role needs only a subgraph.
Candidate dispatch supplies an independently checked inverse map. -/
def Map.check (m : Map) (source target : List Face) : Bool :=
  decide (m.nodes.length = 29 + source.length) &&
  m.nodes.all (fun v => decide (v < 49)) &&
  (List.range 12).all (fun j => decide (m.node j = m.cycle.index j)) &&
  (rods source).all (fun e =>
    (rods target).contains (sortedEdge (m.node e.1) (m.node e.2)))

theorem Map.check_anchor {m : Map} {source target : List Face}
    (hc : m.check source target = true) {i : ℕ} (hi : i < 12) :
    m.node i = m.cycle.index i := by
  have h := hc
  simp only [check,Bool.and_eq_true] at h
  have hall : (List.range 12).all (fun j => decide (m.node j=m.cycle.index j))=true := by tauto
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem Map.check_node {m : Map} {source target : List Face}
    (hc : m.check source target = true) {i : ℕ} (hi : i < 29 + source.length) :
    m.node i < 49 := by
  have h := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hlen : m.nodes.length = 29 + source.length := by tauto
  have hall : m.nodes.all (fun v => decide (v < 49))=true := by tauto
  have hi' : i < m.nodes.length := by omega
  have hm : m.node i = m.nodes[i] := by simp [node,List.getElem?_eq_getElem hi']
  rw [hm]
  exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem hi'))

theorem Map.check_rod {m : Map} {source target : List Face}
    (hc : m.check source target = true) {e : Edge} (he : e ∈ rods source) :
    sortedEdge (m.node e.1) (m.node e.2) ∈ rods target := by
  have h := hc
  simp only [check,Bool.and_eq_true] at h
  have hall : (rods source).all (fun e =>
      (rods target).contains (sortedEdge (m.node e.1) (m.node e.2))) = true := by tauto
  simpa only [List.contains_iff_mem] using List.all_eq_true.mp hall e he

def Map.transport {m : Map} {source target : List Face} {ρ : ℝ}
    (hc : m.check source target = true) (X : LiftedRealization target ρ) :
    LiftedRealization source ρ where
  node := fun i => m.cycle.frame X.turn (X.node (m.node i))
  turn := m.cycle.turn X.turn
  anchor := by
    intro i hi
    rw [Map.check_anchor hc hi,X.anchor _ (m.cycle.index_lt i),m.cycle.frame_point]
  rod := by
    intro e he
    rw [m.cycle.frame_length]
    have hr := X.rod _ (Map.check_rod hc he)
    rwa [sorted_rod_length] at hr
  period := m.cycle.turn_period X.turn
  ordered := by
    intro i j hij hj
    have hstep (k : ℕ) (hk : k < 12) :
        m.cycle.turn X.turn k ≤ m.cycle.turn X.turn (k+1) := by
      have he := m.cycle.turn_step X.turn X.period ⟨k,hk⟩
      have hm := m.cycle.gapIndex_lt ⟨k,hk⟩
      have hge := X.ordered (m.cycle.gapIndex ⟨k,hk⟩)
        (m.cycle.gapIndex ⟨k,hk⟩+1) (by omega) (by omega)
      linarith
    revert hij hj
    induction j with
    | zero =>
      intro hij hj
      have hi : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j ih =>
      intro hij hj
      by_cases he : i = j+1
      · subst i; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hstep j (by omega))
  arc_upper := by
    intro i hi
    rw [m.cycle.turn_step X.turn X.period ⟨i,hi⟩]
    exact X.arc_upper _ (m.cycle.gapIndex_lt ⟨i,hi⟩)

theorem Map.transport_norm {m : Map} {source target : List Face} {ρ : ℝ}
    (hc : m.check source target = true) (X : LiftedRealization target ρ)
    (hnorm : ∀ i < 49,sqNorm (X.node i) ≤ 1) :
    ∀ i < 29 + source.length,sqNorm ((m.transport hc X).node i) ≤ 1 := by
  intro i hi
  change sqNorm (m.cycle.frame X.turn (X.node (m.node i))) ≤ 1
  rw [m.cycle.frame_norm]
  exact hnorm _ (Map.check_node hc hi)

end
end DiskCovering.N17.Lower.Classification.NetworkTransport
