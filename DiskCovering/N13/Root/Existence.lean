module

public import DiskCovering.N13.Root.Accepted
public import DiskCovering.Exact.Root.BoxContraction

@[expose] public section

namespace DiskCovering.N13.Root

open scoped BigOperators Matrix

noncomputable section

def midpoint (i : Index) : ℝ := midpointQ i

def system (x : Index → ℝ) (i : Index) : ℝ := rowEval (row i) x

def remainder (x : Index → ℝ) (i : Index) : ℝ := rowRem (row i) x

def jac : Square ℝ := fun i j => (jacQ i j : ℝ)

def inverse : Square ℝ := fun i j => (inverseQ i j : ℝ)

theorem boxWidth_nonneg : 0 ≤ (boxWidth : ℝ) := by norm_num [boxWidth]

theorem expansion (h : Index → ℝ) :
    system (midpoint+h) = system midpoint + jac *ᵥ h + remainder h := by
  funext i
  change rowEval (row i) (midpoint+h) =
    rowEval (row i) midpoint + (∑ j, (jacQ i j : ℝ)*h j) + rowRem (row i) h
  rw [row_expand]
  have hcast (j : Index) : rowPartial (row i) midpoint j =
      ((rowPartial (row i) midpointQ j : ℚ) : ℝ) := row_partial_cast (row i) midpointQ j
  simp only [hcast, jacQ_eq]

private theorem residual_norm (A B : Square ℝ) (a b : Square ℚ)
    (ha : ∀ i j, A i j = (a i j : ℝ)) (hb : ∀ i j, B i j = (b i j : ℝ))
    (hrow : ∀ i, residualRow a b i ≤ 1/4) :
    Exact.Matrix.HarmonicResponse.rowNorm (1-A*B) ≤ (1 : ℝ)/4 := by
  have h := Exact.Root.RationalContractionBounds.row_norm_le (1-A*B) (1-a*b)
    (Exact.Root.RationalContractionBounds.residual_cast A B a b ha hb) (1/4) (by norm_num) hrow
  simpa using h

private theorem seed_norm :
    ‖inverse *ᵥ system midpoint‖ ≤ (boxWidth : ℝ)/2 := by
  have hcast (i : Index) :
      (inverse *ᵥ system midpoint) i = ((inverseQ *ᵥ seedQ) i : ℚ) := by
    have heval (j : Index) : rowEval (row j) midpoint = ((rowEval (row j) midpointQ : ℚ) : ℝ) :=
      row_eval_cast (row j) midpointQ
    simp only [Matrix.mulVec, dotProduct, inverse, system, seedQ_eq,
      heval, Rat.cast_sum, Rat.cast_mul]
  have h := Exact.Root.RationalContractionBounds.vector_norm_le _ _ hcast (boxWidth/2)
    (by norm_num [boxWidth]) (fun i => (row_checked accepted i).2.2.2.1)
  simpa using h

private theorem remainder_lipschitz (h k : Index → ℝ) (hh : ‖h‖ ≤ (boxWidth : ℝ))
    (hk : ‖k‖ ≤ (boxWidth : ℝ)) :
    ‖remainder h - remainder k‖ ≤ (2000 * (boxWidth : ℝ)) * ‖h-k‖ := by
  have hw := boxWidth_nonneg
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))).2
  intro i
  change ‖rowRem (row i) h - rowRem (row i) k‖ ≤ _
  rw [Real.norm_eq_abs]
  have hr := row_difference (row i) h k hh hk
  have hmass : (rowWeight (row i) : ℝ) ≤ 1000 := by
    exact_mod_cast (row_checked accepted i).2.2.2.2
  calc
    _ ≤ (rowWeight (row i) : ℝ) * (2 * (boxWidth : ℝ) * ‖h-k‖) := hr
    _ ≤ 1000 * (2 * (boxWidth : ℝ) * ‖h-k‖) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by ring

theorem existsUniqueRoot :
    ∃! x : Index → ℝ, x ∈ Metric.closedBall midpoint (boxWidth : ℝ) ∧ system x = 0 := by
  apply Exact.Root.PolynomialContraction.exists_unique_zero system remainder midpoint jac inverse
    (boxWidth : ℝ) 400 (2000 * (boxWidth : ℝ)) boxWidth_nonneg expansion
  · exact residual_norm inverse jac inverseQ jacQ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i => (row_checked accepted i).1)
  · exact residual_norm jac inverse jacQ inverseQ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i => (row_checked accepted i).2.1)
  · have h := Exact.Root.RationalContractionBounds.row_norm_le inverse inverseQ (fun _ _ => rfl)
        400 (by norm_num) (fun i => (row_checked accepted i).2.2.1)
    simpa using h
  · exact mul_nonneg (by norm_num) boxWidth_nonneg
  · norm_num [boxWidth]
  · exact remainder_lipschitz
  · exact seed_norm

def exactRoot : Index → ℝ := Classical.choose existsUniqueRoot.exists

theorem exactRoot_spec :
    exactRoot ∈ Metric.closedBall midpoint (boxWidth : ℝ) ∧ system exactRoot = 0 :=
  Classical.choose_spec existsUniqueRoot.exists

theorem exactRoot_mem (i : Index) : |exactRoot i - (midpointQ i : ℝ)| ≤ (boxWidth : ℝ) := by
  have h := exactRoot_spec.1
  rw [← Exact.Root.BoxContraction.box_eq_closedBall midpoint boxWidth_nonneg] at h
  exact h i

theorem exactRoot_zero (i : Index) : rowEval (row i) exactRoot = 0 :=
  congrFun exactRoot_spec.2 i

end
end DiskCovering.N13.Root
