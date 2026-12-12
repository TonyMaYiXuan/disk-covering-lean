module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! Semantics of sparse integer contributions accumulated in a flat array. -/
namespace DiskCovering.Exact.Matrix.SparseAccum

def sparseAdd (values : Array ℤ) (j : ℕ) (v : ℤ) : Array ℤ :=
  if j < values.size then values.set! j (values.getD j 0 + v) else values

@[simp] theorem sparseAdd_size (a : Array ℤ) (i : ℕ) (v : ℤ) :
    (sparseAdd a i v).size = a.size := by
  by_cases h : i < a.size <;> simp [sparseAdd, h]

/-- An out-of-range contribution leaves the array unchanged. -/
theorem sparseAdd_out_of_bounds (a : Array ℤ) (i : ℕ) (v : ℤ)
    (h : a.size ≤ i) : sparseAdd a i v = a := by
  simp [sparseAdd, Nat.not_lt.mpr h]

theorem sparseAdd_read (a : Array ℤ) (i j : ℕ) (v : ℤ) (hj : j < a.size) :
    (sparseAdd a i v).getD j 0 = a.getD j 0 + (if i = j then v else 0) := by
  by_cases hij : i = j
  · subst i
    simp [sparseAdd, hj, Array.set!_eq_setIfInBounds,
      Array.getD_eq_getD_getElem?]
  · by_cases hi : i < a.size <;>
      simp [sparseAdd, hi, hij, Array.set!_eq_setIfInBounds,
        Array.getD_eq_getD_getElem?]

def sparseFold (a : Array ℤ) (terms : List (ℕ × ℤ)) : Array ℤ :=
  terms.foldl (fun values term => sparseAdd values term.1 term.2) a

def sparseProjection (terms : List (ℕ × ℤ)) (j : ℕ) : ℤ :=
  (terms.map fun term => if term.1 = j then term.2 else 0).sum

@[simp] theorem sparseFold_size (a : Array ℤ) (terms : List (ℕ × ℤ)) :
    (sparseFold a terms).size = a.size := by
  induction terms generalizing a with
  | nil => rfl
  | cons term rest ih =>
      simp only [sparseFold, List.foldl_cons]
      simpa only [sparseFold, sparseAdd_size] using ih (sparseAdd a term.1 term.2)

theorem sparseFold_read (a : Array ℤ) (terms : List (ℕ × ℤ)) (j : ℕ)
    (hj : j < a.size) :
    (sparseFold a terms).getD j 0 = a.getD j 0 + sparseProjection terms j := by
  induction terms generalizing a with
  | nil => simp [sparseFold, sparseProjection]
  | cons term rest ih =>
      have hj' : j < (sparseAdd a term.1 term.2).size := by simpa using hj
      have h := ih (sparseAdd a term.1 term.2) hj'
      simp only [sparseFold, List.foldl_cons] at h ⊢
      rw [h, sparseAdd_read a term.1 j term.2 hj]
      simp only [sparseProjection, List.map_cons, List.sum_cons]
      simp only [add_assoc]

end DiskCovering.Exact.Matrix.SparseAccum
