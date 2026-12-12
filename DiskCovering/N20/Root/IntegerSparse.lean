module

public import DiskCovering.N20.Root.IntegerArithmetic

@[expose] public section

/-! Sparse accumulation preserves every valid Jacobian column. -/
namespace DiskCovering.N20.Root.IntegerArithmetic

open Quadratic

@[simp] private theorem projection_nil (j : ℕ) :
    Exact.Matrix.SparseAccum.sparseProjection [] j = 0 := by
  simp [Exact.Matrix.SparseAccum.sparseProjection]

@[simp] private theorem projection_cons (t : ℕ × ℤ) (ts : List (ℕ × ℤ)) (j : ℕ) :
    Exact.Matrix.SparseAccum.sparseProjection (t :: ts) j =
      (if t.1 = j then t.2 else 0) + Exact.Matrix.SparseAccum.sparseProjection ts j := by
  simp [Exact.Matrix.SparseAccum.sparseProjection]

private theorem projection_append (as bs : List (ℕ × ℤ)) (j : ℕ) :
    Exact.Matrix.SparseAccum.sparseProjection (as ++ bs) j =
      Exact.Matrix.SparseAccum.sparseProjection as j + Exact.Matrix.SparseAccum.sparseProjection bs j := by
  simp [Exact.Matrix.SparseAccum.sparseProjection]

private theorem linear_projection {n : ℕ} (xs : List (LinearTerm n))
    (q w : ℤ) (j : Fin n) :
    Exact.Matrix.SparseAccum.sparseProjection
      (xs.map (fun t => (t.index.val, w * t.coefficient.num * q))) j.val =
      w * (xs.map (fun t => if j = t.index then t.coefficient.num * q else 0)).sum := by
  induction xs with
  | nil => simp [Exact.Matrix.SparseAccum.sparseProjection]
  | cons t xs ih =>
      simp only [List.map_cons, projection_cons, List.sum_cons, mul_add, ← ih]
      by_cases h : j = t.index <;> simp [Fin.val_inj, eq_comm, h, mul_assoc]

private theorem quadratic_projection {n : ℕ} (xs : List (QuadraticTerm n))
    (x : Fin n → ℤ) (w : ℤ) (j : Fin n) :
    Exact.Matrix.SparseAccum.sparseProjection (xs.flatMap (fun t =>
      [(t.left.val, w * t.coefficient.num * x t.right),
       (t.right.val, w * t.coefficient.num * x t.left)])) j.val =
      w * (xs.map (fun t => t.coefficient.num *
        ((if j = t.left then x t.right else 0) +
         (if j = t.right then x t.left else 0)))).sum := by
  induction xs with
  | nil => simp [Exact.Matrix.SparseAccum.sparseProjection]
  | cons t xs ih =>
      rw [List.flatMap_cons, projection_append]
      simp only [projection_cons, projection_nil, add_zero, List.map_cons, List.sum_cons]
      rw [ih]
      simp only [Fin.val_inj,
        show t.left = j ↔ j = t.left from eq_comm,
        show t.right = j ↔ j = t.right from eq_comm]
      split_ifs <;> ring

theorem derivativeTerms_projection {n : ℕ} (p : Polynomial n) (x : Fin n → ℤ)
    (q w : ℤ) (j : Fin n) :
    Exact.Matrix.SparseAccum.sparseProjection (derivativeTerms p x q w) j.val =
      w * partialNumerator p x q j := by
  simp only [derivativeTerms, Exact.Matrix.SparseAccum.sparseProjection, List.map_append, List.sum_append]
  rw [← Exact.Matrix.SparseAccum.sparseProjection, ← Exact.Matrix.SparseAccum.sparseProjection,
    linear_projection, quadratic_projection]
  simp only [partialNumerator, mul_add]

theorem derivativeTerms_fold_read {n : ℕ} (a : Array ℤ) (p : Polynomial n)
    (x : Fin n → ℤ) (q w : ℤ) (j : Fin n) (hj : j.val < a.size) :
    (Exact.Matrix.SparseAccum.sparseFold a (derivativeTerms p x q w)).getD j.val 0 =
      a.getD j.val 0 + w * partialNumerator p x q j := by
  rw [Exact.Matrix.SparseAccum.sparseFold_read a (derivativeTerms p x q w) j.val hj,
    derivativeTerms_projection]

def derivativeFolds {n : ℕ} (a : Array ℤ) (items : List (Polynomial n × ℤ))
    (x : Fin n → ℤ) (q : ℤ) : Array ℤ :=
  items.foldl (fun values item =>
    Exact.Matrix.SparseAccum.sparseFold values (derivativeTerms item.1 x q item.2)) a

@[simp] theorem derivativeFolds_size {n : ℕ} (a : Array ℤ)
    (items : List (Polynomial n × ℤ)) (x : Fin n → ℤ) (q : ℤ) :
    (derivativeFolds a items x q).size = a.size := by
  induction items generalizing a with
  | nil => rfl
  | cons item rest ih =>
      simp only [derivativeFolds, List.foldl_cons]
      simpa only [derivativeFolds, Exact.Matrix.SparseAccum.sparseFold_size] using
        ih (Exact.Matrix.SparseAccum.sparseFold a (derivativeTerms item.1 x q item.2))

theorem derivativeFolds_read {n : ℕ} (a : Array ℤ) (items : List (Polynomial n × ℤ))
    (x : Fin n → ℤ) (q : ℤ) (j : Fin n) (hj : j.val < a.size) :
    (derivativeFolds a items x q).getD j.val 0 = a.getD j.val 0 +
      (items.map fun item => item.2 * partialNumerator item.1 x q j).sum := by
  induction items generalizing a with
  | nil => simp [derivativeFolds]
  | cons item rest ih =>
      have hj' : j.val < (Exact.Matrix.SparseAccum.sparseFold a (derivativeTerms item.1 x q item.2)).size := by
        simpa using hj
      have h := ih (Exact.Matrix.SparseAccum.sparseFold a (derivativeTerms item.1 x q item.2)) hj'
      simp only [derivativeFolds, List.foldl_cons] at h ⊢
      rw [h, derivativeTerms_fold_read a item.1 x q item.2 j hj]
      simp only [List.map_cons, List.sum_cons, add_assoc]

end DiskCovering.N20.Root.IntegerArithmetic
