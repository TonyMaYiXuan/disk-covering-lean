module

public import DiskCovering.N12.Lower.Candidate.Lower
public import DiskCovering.N12.Lower.Metric.Partition
public import DiskCovering.N12.Lower.Classification.OrbitRealization
meta import DiskCovering.N12.Lower.Candidate.Lower
meta import DiskCovering.N12.Lower.Metric.Partition
meta import DiskCovering.N12.Lower.Classification.OrbitRealization

@[expose] public section
/-! The original 36-edge KKT stress is a literal subgraph of the original
13-face candidate.  Its six witness nodes retain the corresponding actual
face witnesses.  No symmetry is imposed on a competing realization. -/

namespace DiskCovering.N12.Candidate
open scoped BigOperators
open Classification DiskCovering.N12.Metric DiskCovering.CosinePolynomial

/-- The six active faces have original indices 3,7,11,2,6,10. -/
private instance : NeZero (graphVertexCount 9 3 candidateFaces) := ⟨by decide⟩

private def stressNode : Fin 27 → Fin (graphVertexCount 9 3 candidateFaces) :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,
    24,28,32,23,27,31]

private theorem stressNode_anchor (i : Fin 9) :
    stressNode (Fin.castAdd 18 i) = anchorVertex 9 3 candidateFaces i := by
  fin_cases i <;> rfl

private theorem original_stress_edges : ∀ e : Fin 36,
    ((stressNode (stressEdges e).1).val,(stressNode (stressEdges e).2).val) ∈
      graphEdges 9 3 candidateFaces := by
  native_decide

private theorem pairIndices_increasing : ∀ e : Fin 36,
    (pairIndices e).1 ≤ (pairIndices e).2 := by native_decide

theorem phase_eq_segment (g : Fin 9 → ℝ) (e : Fin 36) :
    phase (fun k => (frequency e k : ℝ)) g =
      Exact.GapAngleBox.segmentSumR g (pairIndices e).1.val (pairIndices e).2.val := by
  unfold phase frequency Exact.GapAngleBox.segmentSumR
  apply Finset.sum_congr rfl
  intro k _
  change _ = if (pairIndices e).1.val ≤ k.val ∧ k.val < (pairIndices e).2.val then g k else 0
  by_cases h : (pairIndices e).1.val ≤ k.val ∧ k.val < (pairIndices e).2.val
  · have h' : (pairIndices e).1 ≤ k ∧ k < (pairIndices e).2 := h
    simp [h]
  · have h' : ¬ ((pairIndices e).1 ≤ k ∧ k < (pairIndices e).2) := h
    simp [h']

noncomputable section

theorem realized_candidate_lower {r : ℝ}
    (R : Realization 9 3 candidateFaces r) : radius^2 ≤ r^2 := by
  let p : Fin 27 → Point := fun v => R.point (stressNode v)
  have hg : Admissible R.gap := by
    refine ⟨fun i => ⟨(R.gap_pos i).le,?_⟩,R.gap_sum⟩
    simpa only [delta,angleCap] using R.gap_le i
  have hrods : ∀ e, sqDist (p (stressEdges e).1) (p (stressEdges e).2) ≤ r^2 := by
    intro e
    exact R.rods _ (original_stress_edges e)
      (stressNode (stressEdges e).1).isLt (stressNode (stressEdges e).2).isLt
  have harcs : ∀ e, sqDist (p (Fin.castAdd 18 (pairIndices e).1))
      (p (Fin.castAdd 18 (pairIndices e).2)) =
      2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) R.gap)) := by
    intro e
    simp only [p,stressNode_anchor,phase_eq_segment]
    exact R.arcs _ _ (pairIndices_increasing e)
  exact radius_sq_le_candidate_rods R.gap hg p r harcs hrods

private theorem candidateFaces_bounds : ∀ f ∈ candidateFaces,
    f.a < f.b ∧ f.b < f.c ∧ f.c < 9+3 := by native_decide

private theorem original_candidate_length :
    ∀ e, catalog9_3[21015]? = some e → e.faces.length = candidateFaces.length := by
  intro e he
  have h : (catalog9_3[21015]?).map (fun z => z.faces.length) =
      some candidateFaces.length := by native_decide
  simpa only [he,Option.map_some,Option.some.injEq] using h

theorem catalog_candidate_lower (e : CatalogEntry)
    (he : catalog9_3[21015]? = some e) {r : ℝ}
    (R : Realization 9 3 e.faces r) : radius^2 ≤ r^2 := by
  obtain ⟨e',he',_,horbit⟩ := candidate_orbit_binding
  have heq : e' = e := Option.some.inj (he'.symm.trans he)
  subst e'
  obtain ⟨R'⟩ := realization_of_orbit Family.b9i3 R
    candidateFaces_bounds (original_candidate_length e he) horbit
  exact realized_candidate_lower R'

end
end DiskCovering.N12.Candidate
