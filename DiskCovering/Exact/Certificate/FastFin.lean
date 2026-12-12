module

public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
Compiler-only linear lookup for function vectors `![...]`.

In the fixed toolchain `Fin.cases` is defined using `Fin.induction`. Strict
execution of nested vector constructors can evaluate discarded recursive
results. The kernel-proved compiler simplification below uses a direct case
split instead. Logical vector definitions and every stored entry stay intact.
-/
namespace DiskCovering.Exact.Certificate

universe u

def fastVecCons {α : Type u} {n : ℕ} (head : α) (tail : Fin n → α)
    (i : Fin (n + 1)) : α :=
  match h : i.val with
  | 0 => head
  | j + 1 => tail ⟨j, by have hi := i.isLt; omega⟩

@[csimp] theorem vecCons_eq_fastVecCons : @Matrix.vecCons = @fastVecCons := by
  funext α n head tail i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

end DiskCovering.Exact.Certificate

open Lean Elab Term in
/-- Re-elaborate an existing monomorphic definition's body so that a proved
compiler simplification can apply without recompiling its earlier consumers.
The body comes from the original declaration; no input table is duplicated.
Use an accompanying `rfl` equality to connect the new compiled entry point.
-/
elab "compiledBody% " id:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let .defnInfo info ← getConstInfo name
    | throwError "compiledBody% expects a definition"
  unless info.levelParams.isEmpty do
    throwError "compiledBody% expects a monomorphic definition"
  return info.value
