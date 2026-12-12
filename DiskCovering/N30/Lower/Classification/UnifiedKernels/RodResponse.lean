module

public import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.Energy.Graph.RoundedSchurAngles

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.RodResponse
open Energy.Graph (edgeNetwork weightedEnergy)

open DiskCovering.Energy Energy.Graph
open scoped BigOperators

/-- Symmetric integer conductances on exactly the given physical rods. -/
def natEdgeNetwork {n : ℕ} {E : Type*} [Fintype E]
    (edges : E → Fin n × Fin n) (w : E → ℕ) : Energy.Graph.RoundedSchur.Matrix n := fun i j =>
  ∑ e, if (edges e).1 ≠ (edges e).2 then
    (if (edges e).1 = i ∧ (edges e).2 = j then w e else 0) +
    (if (edges e).1 = j ∧ (edges e).2 = i then w e else 0) else 0

theorem realMatrix_natEdgeNetwork {n : ℕ} {E : Type*} [Fintype E]
    (edges : E → Fin n × Fin n) (w : E → ℕ) :
    Energy.Graph.RoundedSchur.realMatrix (natEdgeNetwork edges w) = edgeNetwork edges (fun e => (w e : ℝ)) := by
  funext i j
  unfold Energy.Graph.RoundedSchur.realMatrix natEdgeNetwork edgeNetwork
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_add, Nat.cast_zero]

theorem natEdgeNetwork_wellFormed {n : ℕ} {E : Type*} [Fintype E]
    (edges : E → Fin n × Fin n) (w : E → ℕ) :
    Energy.Graph.RoundedSchur.WellFormed (natEdgeNetwork edges w) := by
  constructor
  · intro i j
    unfold natEdgeNetwork
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : (edges e).1 ≠ (edges e).2
    · simp [h, add_comm]
    · simp [h]
  · intro i
    unfold natEdgeNetwork
    apply Finset.sum_eq_zero
    intro e _
    by_cases h : (edges e).1 ≠ (edges e).2
    · have off : ¬((edges e).1 = i ∧ (edges e).2 = i) := fun a => h (a.1.trans a.2.symm)
      simp [h, off]
    · simp [h]

/-- Skip isolated vertices. Both the pivots and the successive tables depend only on integer input. -/
def activePivots {n : ℕ} : List (Fin n) → Energy.Graph.RoundedSchur.Table → List Nat
  | [], _ => []
  | p :: ps, t =>
    if 0 < Energy.Graph.RoundedSchur.total (Energy.Graph.RoundedSchur.tableView t) p then
      p.val :: activePivots ps
        (Energy.Graph.RoundedSchur.tableOfMatrix (Energy.Graph.RoundedSchur.eliminate (Energy.Graph.RoundedSchur.tableView t) p))
    else activePivots ps t

theorem response_le_weighted {n : ℕ} {E : Type*} [Fintype E]
    (edges : E → Fin n × Fin n) (w : E → ℕ) (ps : List Nat)
    (input out : Energy.Graph.RoundedSchur.Table)
    (wf : Energy.Graph.RoundedSchur.WellFormed (Energy.Graph.RoundedSchur.tableView (n := n) input))
    (bind : Energy.Graph.RoundedSchur.realMatrix (Energy.Graph.RoundedSchur.tableView (n := n) input) =
      edgeNetwork edges (fun e => (w e : ℝ)))
    (accepted : Energy.Graph.RoundedSchur.runIndicesTable (n := n) ps input = some out)
    (z : Fin n → Point) :
    networkEnergy (Energy.Graph.RoundedSchur.realMatrix (Energy.Graph.RoundedSchur.tableView out)) z ≤
      weightedEnergy edges (fun e => (w e : ℝ)) z := by
  have h := (Energy.Graph.RoundedSchur.runIndicesTable_sound ps input out wf accepted).2 z
  rwa [bind, networkEnergy_edgeNetwork] at h

theorem response_le_budget {n : ℕ} {E : Type*} [Fintype E]
    (edges : E → Fin n × Fin n) (w : E → ℕ) (ps : List Nat)
    (input out : Energy.Graph.RoundedSchur.Table)
    (wf : Energy.Graph.RoundedSchur.WellFormed (Energy.Graph.RoundedSchur.tableView (n := n) input))
    (bind : Energy.Graph.RoundedSchur.realMatrix (Energy.Graph.RoundedSchur.tableView (n := n) input) =
      edgeNetwork edges (fun e => (w e : ℝ)))
    (accepted : Energy.Graph.RoundedSchur.runIndicesTable (n := n) ps input = some out)
    (z : Fin n → Point) (bound : E → ℝ)
    (rods : ∀ e, sqDist (z (edges e).1) (z (edges e).2) ≤ bound e) :
    networkEnergy (Energy.Graph.RoundedSchur.realMatrix (Energy.Graph.RoundedSchur.tableView out)) z ≤
      ∑ e, (w e : ℝ) * bound e := by
  refine (response_le_weighted edges w ps input out wf bind accepted z).trans ?_
  unfold weightedEnergy
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (rods e) (Nat.cast_nonneg _))

/-- Both arrays in this bridge can be checked using only finite integer equalities. -/
theorem weighted_response_le_budget {n : ℕ} {E F : Type*} [Fintype E] [Fintype F]
    (edges : E → Fin n × Fin n) (w : E → ℕ)
    (pairs : F → Fin n × Fin n) (v : F → ℕ) (ps : List Nat)
    (accepted : Energy.Graph.RoundedSchur.runIndicesTable (n := n) ps
      (Energy.Graph.RoundedSchur.tableOfMatrix (natEdgeNetwork edges w)) =
      some (Energy.Graph.RoundedSchur.tableOfMatrix (natEdgeNetwork pairs v)))
    (z : Fin n → Point) (bound : E → ℝ)
    (rods : ∀ e, sqDist (z (edges e).1) (z (edges e).2) ≤ bound e) :
    weightedEnergy pairs (fun f => (v f : ℝ)) z ≤ ∑ e, (w e : ℝ) * bound e := by
  have wf := natEdgeNetwork_wellFormed edges w
  have h := (Energy.Graph.RoundedSchur.runIndicesTable_sound (n := n) ps _ _
    (by simpa only [Energy.Graph.RoundedSchur.tableView_ofMatrix] using wf) accepted).2 z
  simp only [Energy.Graph.RoundedSchur.tableView_ofMatrix, realMatrix_natEdgeNetwork, networkEnergy_edgeNetwork] at h
  exact h.trans (Finset.sum_le_sum (fun e _ =>
    mul_le_mul_of_nonneg_left (rods e) (Nat.cast_nonneg (w e))))

/-- Each verified support is applied to the same realized arc used in its interval hypothesis. -/
theorem sum_support_lower {I : Type*} [Fintype I] (k slope intercept lo hi : I → ℚ)
    (cert : I → Energy.Graph.RoundedSchurAngles.Certificate) (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (checked : ∀ i, Energy.Graph.RoundedSchurAngles.check (k i) (slope i) (intercept i) (lo i) (hi i) (cert i) = true)
    (inside : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) :
    (∑ i, w i * ((slope i : ℝ) * x i + (intercept i : ℝ))) ≤
      ∑ i, w i * Energy.Graph.RoundedSchurAngles.energy (k i) (x i) := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (Energy.Graph.RoundedSchurAngles.sound (k i) (slope i) (intercept i) (lo i) (hi i) (cert i) (checked i) (inside i))
    (hw i)

/-- A common cap and the unit sum give a lower bound for every distribution of the circle gaps. -/
theorem threshold_lower {I : Type*} [Fintype I] (g coef : I → ℝ) (G t : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hG : ∀ i, g i ≤ G) (total : ∑ i, g i = 1) :
    t + G * (∑ i, min 0 (coef i - t)) ≤ ∑ i, coef i * g i := by
  have one (i : I) : G * min 0 (coef i - t) ≤ (coef i - t) * g i := by
    by_cases h : coef i - t ≤ 0
    · rw [min_eq_right h, mul_comm G]
      exact mul_le_mul_of_nonpos_left (hG i) h
    · rw [min_eq_left (le_of_not_ge h), mul_zero]
      exact mul_nonneg (le_of_not_ge h) (hg i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  simp_rw [sub_mul] at h
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, total, mul_one] at h
  linarith only [h]

end DiskCovering.N30.Lower.Classification.UnifiedKernels.RodResponse
