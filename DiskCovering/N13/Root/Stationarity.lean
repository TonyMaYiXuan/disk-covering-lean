module

public import DiskCovering.N13.Root.AnchorPositive
meta import DiskCovering.N13.Root.AnchorMatrix
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.N13.Root.AnchorPositive

@[expose] public section

namespace DiskCovering.N13.Root.AnchorMatrix

open scoped BigOperators

def weightedPartial (j m : Index) : Term 119 → List (Term 119)
  | .constant _ => []
  | .linear a i => if j = i then [.linear a m] else []
  | .quadratic a i k =>
    (if j = i then [.quadratic a k m] else []) ++
      (if j = k then [.quadratic a i m] else [])

theorem eval_append (p q : List (Term 119)) (x : Index → ℝ) :
    rowEval (p ++ q) x = rowEval p x + rowEval q x := by
  simp [rowEval]

theorem eval_weightedPartial (t : Term 119) (j m : Index) (x : Index → ℝ) :
    rowEval (weightedPartial j m t) x = x m * t.partial x j := by
  cases t with
  | constant a => simp [weightedPartial, rowEval, Term.partial]
  | linear a i =>
    by_cases h : j = i <;> simp [weightedPartial, rowEval, Term.eval, Term.partial, h, mul_comm]
  | quadratic a i k =>
    by_cases hi : j = i <;> by_cases hk : j = k <;>
      simp_all [weightedPartial, rowEval, Term.eval, Term.partial, mul_add, mul_comm, mul_left_comm]

theorem eval_weightedRow (p : List (Term 119)) (j m : Index) (x : Index → ℝ) :
    rowEval (p.flatMap (weightedPartial j m)) x = x m * rowPartial p x j := by
  induction p with
  | nil => simp [rowEval, rowPartial]
  | cons t ts ih =>
    rw [List.flatMap_cons, eval_append, eval_weightedPartial, ih]
    change _ = x m * (t.partial x j + rowPartial ts x j)
    ring

def gradientRow (j : Coordinate) : List (Term 119) :=
  (List.finRange 56).flatMap (fun e =>
    (row (eqIndex e)).flatMap (weightedPartial (geomIndex j) (multiplierIndex e)))

private theorem gradient_binding : ∀ j : Coordinate, row ⟨56+j.val, by omega⟩ = gradientRow j := by
  native_decide

theorem gradient_eval (j : Coordinate) (x : Index → ℝ) :
    rowEval (gradientRow j) x =
      ∑ e : Constraint, x (multiplierIndex e) * rowPartial (row (eqIndex e)) x (geomIndex j) := by
  let f (e : Constraint) := (row (eqIndex e)).flatMap
    (weightedPartial (geomIndex j) (multiplierIndex e))
  have hl (es : List Constraint) : rowEval (es.flatMap f) x =
      (es.map (fun e => x (multiplierIndex e) * rowPartial (row (eqIndex e)) x (geomIndex j))).sum := by
    induction es with
    | nil => simp [rowEval]
    | cons e es ih =>
      rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]
      simp only [f, eval_weightedRow]
  exact (hl (List.finRange 56)).trans (Fin.sum_univ_def _).symm

theorem stationary (j : Coordinate) :
    (∑ e : Constraint, exactRoot (multiplierIndex e) *
        rowPartial (row (eqIndex e)) exactRoot (geomIndex j)) = 0 := by
  rw [← gradient_eval, ← gradient_binding]
  exact exactRoot_zero _

noncomputable def action (e : Constraint) (d : Coordinate → ℝ) : ℝ :=
  ∑ j, rowPartial (row (eqIndex e)) exactRoot (geomIndex j) * d j

theorem virtual_work (d : Coordinate → ℝ) :
    (∑ e, exactRoot (multiplierIndex e) * action e d) = 0 := by
  simp only [action, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, stationary, zero_mul, Finset.sum_const_zero]

private theorem weight_box : ∀ e : Fin 47,
    0 < (coordinateBox ⟨63+e.val, by omega⟩).lo := by native_decide

private theorem multiplier_box : ∀ e : Fin 9,
    -(49/2500 : ℚ) < (coordinateBox ⟨110+e.val, by omega⟩).lo := by native_decide

theorem weight_pos (e : Fin 47) : 0 < exactRoot ⟨63+e.val, by omega⟩ := by
  have hl : (0 : ℝ) < ((coordinateBox ⟨63+e.val, by omega⟩).lo : ℝ) := by
    exact_mod_cast weight_box e
  exact hl.trans_le (coordinate_mem _).1

theorem multiplier_lower (e : Fin 9) : -(49/2500 : ℝ) ≤ exactRoot ⟨110+e.val, by omega⟩ := by
  have hl : -(49/2500 : ℝ) < ((coordinateBox ⟨110+e.val, by omega⟩).lo : ℝ) := by
    have he := Rat.cast_lt (K := ℝ).mpr (multiplier_box e)
    norm_num at he ⊢
    exact he
  exact hl.le.trans (coordinate_mem _).1

end DiskCovering.N13.Root.AnchorMatrix
