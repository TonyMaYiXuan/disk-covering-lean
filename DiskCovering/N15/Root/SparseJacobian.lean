module

public import DiskCovering.N15.Root.Input
public import DiskCovering.Exact.Matrix.SparseAccum

@[expose] public section

/-! Sparse integer derivative terms for a quadratic row. -/
namespace DiskCovering.N15.Root

/-- Numerator of the directional partial at an integer center with denominator q. -/
def partialNumerator (p : Quadratic) (x : ℕ → ℤ) (q : ℤ) (j : ℕ) : ℤ :=
  (p.linear.map (fun t => if t.2 = j then t.1 * q else 0)).sum +
    (p.quadratic.map (fun t => t.1 *
      ((if t.2.1 = j then x t.2.2 else 0) +
       (if t.2.2 = j then x t.2.1 else 0)))).sum

/-- Contributions to a weighted Jacobian row, kept sparse. -/
def derivativeTerms (p : Quadratic) (x : ℕ → ℤ) (q w : ℤ) : List (ℕ × ℤ) :=
  p.linear.map (fun t => (t.2, w * t.1 * q)) ++
  p.quadratic.flatMap (fun t =>
    [(t.2.1, w * t.1 * x t.2.2), (t.2.2, w * t.1 * x t.2.1)])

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

private theorem linear_projection (xs : List (ℤ × ℕ)) (q w : ℤ) (j : ℕ) :
    Exact.Matrix.SparseAccum.sparseProjection (xs.map (fun t => (t.2, w * t.1 * q))) j =
      w * (xs.map (fun t => if t.2 = j then t.1 * q else 0)).sum := by
  induction xs with
  | nil => simp [Exact.Matrix.SparseAccum.sparseProjection]
  | cons t xs ih =>
      simp only [List.map_cons, projection_cons, List.sum_cons, mul_add, ← ih]
      by_cases h : t.2 = j <;> simp [h, mul_assoc]

private theorem quadratic_projection (xs : List (ℤ × ℕ × ℕ))
    (x : ℕ → ℤ) (w : ℤ) (j : ℕ) :
    Exact.Matrix.SparseAccum.sparseProjection (xs.flatMap (fun t =>
      [(t.2.1, w * t.1 * x t.2.2), (t.2.2, w * t.1 * x t.2.1)])) j =
      w * (xs.map (fun t => t.1 *
        ((if t.2.1 = j then x t.2.2 else 0) +
         (if t.2.2 = j then x t.2.1 else 0)))).sum := by
  induction xs with
  | nil => simp [Exact.Matrix.SparseAccum.sparseProjection]
  | cons t xs ih =>
      rw [List.flatMap_cons, projection_append]
      simp only [projection_cons, projection_nil, add_zero, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases h1 : t.2.1 = j <;> by_cases h2 : t.2.2 = j <;>
        simp only [h1, h2, ite_true, ite_false, mul_zero, add_zero, zero_add] <;> ring

theorem derivativeTerms_projection (p : Quadratic) (x : ℕ → ℤ) (q w : ℤ) (j : ℕ) :
    Exact.Matrix.SparseAccum.sparseProjection (derivativeTerms p x q w) j =
      w * partialNumerator p x q j := by
  simp only [derivativeTerms, Exact.Matrix.SparseAccum.sparseProjection, List.map_append, List.sum_append]
  rw [← Exact.Matrix.SparseAccum.sparseProjection, ← Exact.Matrix.SparseAccum.sparseProjection,
    linear_projection, quadratic_projection]
  simp only [partialNumerator, mul_add]

/-- For every valid output column, the mutable sparse fold is the weighted
partial derivative numerator plus the original array entry. -/
theorem derivativeTerms_fold_read (a : Array ℤ) (p : Quadratic) (x : ℕ → ℤ)
    (q w : ℤ) (j : ℕ) (hj : j < a.size) :
    (Exact.Matrix.SparseAccum.sparseFold a (derivativeTerms p x q w)).getD j 0 =
      a.getD j 0 + w * partialNumerator p x q j := by
  rw [Exact.Matrix.SparseAccum.sparseFold_read a (derivativeTerms p x q w) j hj,
    derivativeTerms_projection]

end DiskCovering.N15.Root
