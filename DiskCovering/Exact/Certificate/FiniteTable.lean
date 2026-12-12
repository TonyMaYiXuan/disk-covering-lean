module

public import Mathlib.Data.Vector.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-! A finite matrix may be evaluated once and read by its original indices.
The representation is generic; it supplies no mathematical assumption. -/
namespace DiskCovering.Exact.Certificate.FiniteTable
universe u

structure FiniteMatrix (α : Type u) (m n : ℕ) where
  rows : Vector (Vector α n) m

def FiniteMatrix.get {α : Type u} {m n : ℕ} (M : FiniteMatrix α m n)
    (i : Fin m) (j : Fin n) : α := (M.rows.get i).get j

@[noinline] def materialize {α : Type u} {m n : ℕ}
    (M : Fin m → Fin n → α) : FiniteMatrix α m n :=
  ⟨Vector.ofFn fun i => Vector.ofFn fun j => M i j⟩

theorem materialize_get {α : Type u} {m n : ℕ} (M : Fin m → Fin n → α) :
    (materialize M).get = M := by
  funext i j
  simp only [materialize, FiniteMatrix.get, Vector.get, Vector.ofFn, Array.getElem_ofFn]
  apply congrArg₂ M <;> apply Fin.ext <;> rfl

theorem vector_get_ofFn {α : Type u} {n : ℕ} (v : Fin n → α) :
    (Vector.ofFn v).get = v := by
  funext i
  simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
  apply congrArg v
  apply Fin.ext
  rfl

end DiskCovering.Exact.Certificate.FiniteTable
