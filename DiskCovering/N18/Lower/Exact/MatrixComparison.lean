module

public import DiskCovering.Exact.Root.IntegerDifferenceBounds
meta import DiskCovering.Exact.Root.IntegerDifferenceBounds
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-! Compare a transformed integer matrix with rational bounds. Materialize
both inputs outside the finite pair loop, retaining the original predicate. -/
namespace DiskCovering.MatrixComparison
open IntegerDifferenceBounds

def check {n : Nat} (source : Matrix n) (target : Fin n → Fin n → ℚ)
    (transform : Matrix n → Fin n → Fin n → ℚ) : Bool :=
  decide (∀ i j, transform source i j ≤ target i j)

def checkCached {n : Nat} (source : Matrix n) (target : Fin n → Fin n → ℚ)
    (transform : Matrix n → Fin n → Fin n → ℚ) : Bool :=
  let sourceRows := ofMatrix source
  let targetRows := Array.ofFn (fun i => Array.ofFn (target i))
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (transform (view sourceRows) i j ≤ (targetRows.getD i.val #[]).getD j.val 0)

@[csimp] theorem check_eq_cached : @check = @checkCached := by
  funext n source target transform
  apply Bool.eq_iff_iff.mpr
  simp [check, checkCached, List.all_eq_true, view_ofMatrix, Array.getD]

end DiskCovering.MatrixComparison
