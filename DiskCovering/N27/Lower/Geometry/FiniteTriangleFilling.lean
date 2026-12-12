module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
public import Mathlib.Data.ZMod.Basic

@[expose] public section


/-!
# Small triangular fillings from exact incidence

On four or five boundary vertices the complete binary triangle slots,
the F₂ ring boundary, edge multiplicity at most two, and absence of a
four-clique determine a polygon triangulation.  For these sizes every
polygon triangulation is a fan, so the existing `IsFan` interface applies.

The four-clique condition matters: parity and edge counts alone admit a
five-triangle nonorientable filling on five labels.  Actual Voronoi face
consumers discharge the condition by their genuine clique-face theorem.
-/
namespace DiskCovering.N27.Lower.Geometry.FiniteTriangleFan
open DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan (IsFan Triangle edgeMultiplicity triangles4 triangles5 vertices)

open scoped BigOperators

def binaryState {m : ℕ} (row : Fin m → Bool) (j : Fin m) : Fin 3 :=
  if row j then 1 else 0

@[simp] theorem binaryState_ne_zero {m : ℕ} (row : Fin m → Bool) (j : Fin m) :
    binaryState row j≠0 ↔ row j=true := by
  simp only [binaryState]
  cases h : row j <;> simp

def binaryEdge {n m : ℕ} (ts : Fin m → Triangle n)
    (row : Fin m → Bool) (u v : Fin n) : Prop :=
  u≠v ∧ ∃ j,row j=true ∧ u∈vertices (ts j) ∧ v∈vertices (ts j)

instance {n m : ℕ} (ts : Fin m → Triangle n)
    (row : Fin m → Bool) (u v : Fin n) : Decidable (binaryEdge ts row u v) := by
  unfold binaryEdge
  infer_instance

def noFourClique {n m : ℕ} (ts : Fin m → Triangle n) (row : Fin m → Bool) : Prop :=
  ∀ v : Fin 4 → Fin n, Function.Injective v →
    ¬∀ a b,a≠b → binaryEdge ts row (v a) (v b)

instance {n m : ℕ} (ts : Fin m → Triangle n)
    (row : Fin m → Bool) : Decidable (noFourClique ts row) := by
  unfold noFourClique
  infer_instance

def ringPair {n : ℕ} (u v : Fin n) : Prop :=
  finRotate n u=v ∨ finRotate n v=u

instance {n : ℕ} (u v : Fin n) : Decidable (ringPair u v) := by
  unfold ringPair
  infer_instance

def FillingInput {n m : ℕ} (ts : Fin m → Triangle n) (row : Fin m → Bool) : Prop :=
  noFourClique ts row ∧ ∀ u v : Fin n,u≠v →
    edgeMultiplicity ts (binaryState row) u v≤2 ∧
    (edgeMultiplicity ts (binaryState row) u v : ZMod 2)=if ringPair u v then 1 else 0

instance {n m : ℕ} (ts : Fin m → Triangle n)
    (row : Fin m → Bool) : Decidable (FillingInput ts row) := by
  unfold FillingInput
  infer_instance

private theorem filling4_gate : ∀ row : Fin 4 → Bool,
    FillingInput triangles4 row → IsFan triangles4 (binaryState row) := by
  native_decide

private theorem filling5_gate : ∀ row : Fin 10 → Bool,
    FillingInput triangles5 row → IsFan triangles5 (binaryState row) := by
  native_decide

theorem filling4_isFan (row : Fin 4 → Bool) (h : FillingInput triangles4 row) :
    IsFan triangles4 (binaryState row) := filling4_gate row h

theorem filling5_isFan (row : Fin 10 → Bool) (h : FillingInput triangles5 row) :
    IsFan triangles5 (binaryState row) := filling5_gate row h

end DiskCovering.N27.Lower.Geometry.FiniteTriangleFan
