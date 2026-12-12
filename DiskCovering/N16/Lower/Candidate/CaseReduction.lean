module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Candidate.Lower
public import DiskCovering.N16.Lower.Classification.RodTable
public import DiskCovering.N16.Lower.Classification.CaseRealization
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate.Input

open DiskCovering.N16.Lower.Classification

/-- The indexed 78-rod certificate uses exactly the shared table order. -/
theorem full_graph_binding :
    (List.ofFn fullEdges).map (fun e => (e.1.val, e.2.val)) = auxiliary 12 fullFaces := by
  decide +kernel

theorem candidate_census_binding :
    Classification.Input.caseBoundary Classification.Input.candidateCase = 12 ∧
      Classification.Input.caseFaces Classification.Input.candidateCase = fullFaces := by
  decide +kernel

end DiskCovering.N16.Lower.Candidate.Input

namespace DiskCovering.N16.Lower.Candidate

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification

open scoped BigOperators
noncomputable section

def candidateAnglesOf (u : Fin 16 → ℝ) : Candidate.Angle :=
  fun i => 2 * Real.pi * u ⟨i.val, by omega⟩

theorem candidate_turn_cap_le_cap :
    2 * Real.pi * (Classification.Input.gapCapTurns : ℝ) ≤
      (Input.cap : ℝ) := by
  have hp := Real.pi_lt_d6
  norm_num [Classification.Input.gapCapTurns, Input.cap] at hp ⊢
  nlinarith

theorem candidate_gap_eq (u : Fin 16 → ℝ) (i : Candidate.Anchor) :
    2 * Real.pi * caseGap Classification.Input.candidateCase u
      ⟨i.val, by omega⟩ = Candidate.gap (candidateAnglesOf u) i := by
  by_cases hj : i.val + 1 < 12
  · simp [caseGap, Candidate.gap, Candidate.extendedAngle,
      candidateAnglesOf, hj, Input.candidate_census_binding.1]
    ring
  · have hi : i.val = 11 := by omega
    have hii : i = ⟨11, by decide⟩ := Fin.ext hi
    subst i
    simp [caseGap, Candidate.gap, Candidate.extendedAngle,
      candidateAnglesOf, Input.candidate_census_binding.1]
    ring

theorem candidate_ordered_of_angular
    (u : Fin 16 → ℝ) (h : CaseAngularDomain Classification.Input.candidateCase u) :
    Candidate.OrderedDomain (candidateAnglesOf u) := by
  have hB := Input.candidate_census_binding.1
  refine ⟨?_, ?_⟩
  · simp [candidateAnglesOf] at *
    exact h.1
  · intro i
    have hi : i.val < Classification.Input.caseBoundary Classification.Input.candidateCase := by
      simp [hB]
    have hi' := (h.2.1 ⟨i.val, by omega⟩ hi)
    rw [← candidate_gap_eq u i]
    constructor
    · exact mul_nonneg (by positivity) hi'.2.2.1
    · have hpi := candidate_turn_cap_le_cap
      have htwo : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
      have hmul := mul_le_mul_of_nonneg_left hi'.2.2.2 (le_of_lt htwo)
      nlinarith

def candidateRealizationMap (z : ℕ → Point) : Candidate.Node → Point :=
  fun v => z (Input.nodeMap v).val

theorem candidate_anchor_agreement
    (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ)
    (h : CaseRealization Classification.Input.candidateCase u z ρ) :
    Candidate.AnchorAgreement (candidateRealizationMap z) (candidateAnglesOf u) := by
  have hB := Input.candidate_census_binding.1
  intro i
  have hi : i.val < Classification.Input.caseBoundary Classification.Input.candidateCase := by
    simp [hB]
  have hz := h.2.2.1 ⟨i.val, by omega⟩ hi
  simpa [candidateRealizationMap, candidateAnglesOf, Candidate.circlePoint,
    Candidate.anchorNode, Input.anchor_node_binding] using hz

theorem full_edge_mem_auxiliary (e : Fin 78) :
    ((Input.fullEdges e).1.val, (Input.fullEdges e).2.val) ∈
      auxiliary (Classification.Input.caseBoundary Classification.Input.candidateCase)
        (Classification.Input.caseFaces Classification.Input.candidateCase) := by
  have hgraph := Input.full_graph_binding
  have hm :
      ((Input.fullEdges e).1.val, (Input.fullEdges e).2.val) ∈
        (List.ofFn Input.fullEdges).map (fun p => (p.1.val,p.2.val)) := by
    apply List.mem_map.mpr
    refine ⟨Input.fullEdges e, ?_, rfl⟩
    exact List.mem_ofFn.mpr ⟨e, rfl⟩
  have hcensus := Input.candidate_census_binding
  have hgraph' : auxiliary 12 Input.fullFaces =
      auxiliary (Classification.Input.caseBoundary Classification.Input.candidateCase)
        (Classification.Input.caseFaces Classification.Input.candidateCase) := by
    simp [hcensus.1, hcensus.2]
  rw [← hgraph', ← hgraph]
  exact hm

theorem candidate_core_rods
    (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ)
    (h : CaseRealization Classification.Input.candidateCase u z ρ) :
    Candidate.CoreRods (candidateRealizationMap z) ρ := by
  intro e
  have he := Input.core_edge_binding e
  have hmem := full_edge_mem_auxiliary (Input.edgeMap e)
  have hlen := h.2.2.2
    ((Input.fullEdges (Input.edgeMap e)).1.val,
      (Input.fullEdges (Input.edgeMap e)).2.val) hmem
  dsimp [candidateRealizationMap]
  have hs : (Input.nodeMap (Input.edges e).1).val =
      (Input.fullEdges (Input.edgeMap e)).1.val :=
    congrArg (fun p => p.1.val) he
  have ht : (Input.nodeMap (Input.edges e).2).val =
      (Input.fullEdges (Input.edgeMap e)).2.val :=
    congrArg (fun p => p.2.val) he
  rw [hs, ht]
  exact hlen

/-! A classification witness for the distinguished candidate still has to be
translated from the boundary-level case representation to the 38-node core
graph.  This is kept as an explicit semantic obligation: it is not inferred
from the case index or from the fact that the boundary points lie on the unit
circle. -/

def CandidateReductionGoal : Prop :=
  ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
    CaseRealization Classification.Input.candidateCase u z ρ → ρ < radius →
    ∃ (θ : Candidate.Angle) (a : Candidate.Node → Point),
      Candidate.OrderedDomain θ ∧ Candidate.AnchorAgreement a θ ∧
      0 ≤ ρ ∧ Candidate.CoreRods a ρ

theorem candidate_reduction_of_case_realization : CandidateReductionGoal := by
  intro u z ρ hcase _hρ
  refine ⟨candidateAnglesOf u, candidateRealizationMap z,
    candidate_ordered_of_angular u hcase.2.1,
    candidate_anchor_agreement u z ρ hcase,
    hcase.1, candidate_core_rods u z ρ hcase⟩

theorem candidate_case_excluded_of_lower
    (hcandidate : CandidateLowerGoal) (hreduction : CandidateReductionGoal) :
    ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
      CaseRealization Classification.Input.candidateCase u z ρ → ρ < radius → False := by
  intro u z ρ hcase hρ
  obtain ⟨θ, a, hθ, ha, hρ0, hrods⟩ := hreduction u z ρ hcase hρ
  have hlower := hcandidate θ a ρ hθ ha hρ0 hrods
  exact (not_lt_of_ge hlower) hρ

end
end DiskCovering.N16.Lower.Candidate
