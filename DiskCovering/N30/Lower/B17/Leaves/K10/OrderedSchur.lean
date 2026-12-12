module

public import DiskCovering.N30.Lower.B17.Leaves.SparseSchur

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenOrderedSchur
open Geometry.Basic (cross)

open Energy.Schur.Exact.HermitianSchur

private def permutation : Fin 88 → Fin 88 :=
  let table : Array (Fin 88) := #[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 14,
    22, 23, 15, 24, 25, 16, 26, 27, 28, 17, 18, 19, 20, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 41, 85, 87, 51, 81, 58, 77, 86,
    82, 83, 84, 78, 80, 79, 62, 49, 43, 57, 63, 70, 48, 54, 73, 52,
    46, 69, 66, 50, 75, 55, 76, 71, 45, 74, 47, 68, 60, 40, 67, 72,
    53, 44, 65, 61, 56, 42, 59, 64
  ]
  fun i => table[i.val]'(by exact i.isLt)

private def inverse : Fin 88 → Fin 88 :=
  let table : Array (Fin 88) := #[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18,
    21, 25, 26, 27, 28, 14, 16, 17, 19, 20, 22, 23, 24, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 77, 40, 85, 56, 81, 72, 64, 74,
    60, 55, 67, 43, 63, 80, 61, 69, 84, 57, 45, 86, 76, 83, 54, 58,
    87, 82, 66, 78, 75, 65, 59, 71, 79, 62, 73, 68, 70, 46, 51, 53,
    52, 44, 48, 49, 50, 41, 47, 42
  ]
  fun i => table[i.val]'(by exact i.isLt)

private theorem inverse_permutation : ∀ i, inverse (permutation i) = i := by
  decide +kernel

private def rename : Atom 88 → Atom 88
  | .norm a => .norm (permutation a)
  | .rod a b => .rod (permutation a) (permutation b)
  | .cross a b => .cross (permutation a) (permutation b)

private def terms (ts : Terms 88) : Terms 88 :=
  ts.map fun (q,a) => (q, rename a)

/-- The reordered integer elimination reduces fill for the ten-leaf forms.
The original order remains available when the reordered check cannot certify a form. -/
@[no_expose] def check (ts : Terms 88) : Bool :=
  DiskCovering.N30.Lower.B17.Leaves.SparseSchur.check (terms ts) || DiskCovering.N30.Lower.B17.Leaves.SparseSchur.check ts

private theorem evaluation (z : Fin 88 → Point) (ts : Terms 88) :
    eval (z ∘ inverse) (terms ts) = eval z ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q,a⟩
    change (q : ℝ) * (rename a).eval (z ∘ inverse) + eval (z ∘ inverse) (terms tl) = _
    rw [ih]
    cases a <;> simp only [eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, rename, Function.comp_apply, inverse_permutation]

theorem sound (ts : Terms 88) (h : check ts = true) (z : Fin 88 → Point) :
    0 ≤ eval z ts := by
  rcases Bool.or_eq_true_iff.mp h with ordered | original
  · rw [DiskCovering.N30.Lower.B17.Leaves.SparseSchur.check_eq] at ordered
    rw [← evaluation z ts]
    exact Energy.Schur.Exact.HermitianSchur.check_sound _ ordered _
  · rw [DiskCovering.N30.Lower.B17.Leaves.SparseSchur.check_eq] at original
    exact Energy.Schur.Exact.HermitianSchur.check_sound _ original z

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenOrderedSchur
