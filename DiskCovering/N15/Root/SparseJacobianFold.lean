module

public import DiskCovering.N15.Root.SparseJacobian

@[expose] public section

/-! Executable nested sparse updates and their derivative-column semantics. -/
namespace DiskCovering.N15.Root

def derivativeFold (a : Array ℤ) (p : Quadratic) (x : ℕ → ℤ) (q w : ℤ) : Array ℤ :=
  let a := p.linear.foldl (fun a t => Exact.Matrix.SparseAccum.sparseAdd a t.2 (w * t.1 * q)) a
  p.quadratic.foldl (fun a t =>
    let a := Exact.Matrix.SparseAccum.sparseAdd a t.2.1 (w * t.1 * x t.2.2)
    Exact.Matrix.SparseAccum.sparseAdd a t.2.2 (w * t.1 * x t.2.1)) a

theorem derivativeFold_eq_sparseFold (a : Array ℤ) (p : Quadratic)
    (x : ℕ → ℤ) (q w : ℤ) :
    derivativeFold a p x q w = Exact.Matrix.SparseAccum.sparseFold a (derivativeTerms p x q w) := by
  simp [derivativeFold, derivativeTerms, Exact.Matrix.SparseAccum.sparseFold,
    List.foldl_append, List.foldl_map, List.foldl_flatMap]

@[simp] theorem derivativeFold_size (a : Array ℤ) (p : Quadratic)
    (x : ℕ → ℤ) (q w : ℤ) : (derivativeFold a p x q w).size = a.size := by
  rw [derivativeFold_eq_sparseFold]
  exact Exact.Matrix.SparseAccum.sparseFold_size a (derivativeTerms p x q w)

theorem derivativeFold_read (a : Array ℤ) (p : Quadratic) (x : ℕ → ℤ)
    (q w : ℤ) (j : ℕ) (hj : j < a.size) :
    (derivativeFold a p x q w).getD j 0 = a.getD j 0 + w * partialNumerator p x q j := by
  rw [derivativeFold_eq_sparseFold]
  exact derivativeTerms_fold_read a p x q w j hj

def derivativeFolds (a : Array ℤ) (items : List (Quadratic × ℤ))
    (x : ℕ → ℤ) (q : ℤ) : Array ℤ :=
  items.foldl (fun a item => derivativeFold a item.1 x q item.2) a

@[simp] theorem derivativeFolds_size (a : Array ℤ) (items : List (Quadratic × ℤ))
    (x : ℕ → ℤ) (q : ℤ) : (derivativeFolds a items x q).size = a.size := by
  induction items generalizing a with
  | nil => rfl
  | cons item rest ih =>
      simp only [derivativeFolds, List.foldl_cons]
      simpa only [derivativeFolds, derivativeFold_size] using
        ih (derivativeFold a item.1 x q item.2)

theorem derivativeFolds_read (a : Array ℤ) (items : List (Quadratic × ℤ))
    (x : ℕ → ℤ) (q : ℤ) (j : ℕ) (hj : j < a.size) :
    (derivativeFolds a items x q).getD j 0 = a.getD j 0 +
      (items.map fun item => item.2 * partialNumerator item.1 x q j).sum := by
  induction items generalizing a with
  | nil => simp [derivativeFolds]
  | cons item rest ih =>
      have hj' : j < (derivativeFold a item.1 x q item.2).size := by simpa using hj
      have h := ih (derivativeFold a item.1 x q item.2) hj'
      simp only [derivativeFolds, List.foldl_cons] at h ⊢
      rw [h, derivativeFold_read a item.1 x q item.2 j hj]
      simp only [List.map_cons, List.sum_cons, add_assoc]

end DiskCovering.N15.Root
