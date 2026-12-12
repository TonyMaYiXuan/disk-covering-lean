module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
meta import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! A finite four- or five-vertex oriented triangle family whose reduced
boundary contains a Hamiltonian ring is necessarily a triangulated fan.
The three states of each triangle record absence and the two orientations;
edge multiplicity and oriented boundary coefficients are checked exactly. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

open scoped BigOperators
open Function

abbrev Triangle (n : ℕ) := Fin n × Fin n × Fin n

def vertices {n : ℕ} (t : Triangle n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

/-- State 0 means absent; states 1 and 2 give opposite orientations. -/
def orientation (s : Fin 3) : ℤ :=
  if s = 1 then 1 else if s = 2 then -1 else 0

def edgeSign {n : ℕ} (t : Triangle n) (u v : Fin n) : ℤ :=
  if (u = t.1 ∧ v = t.2.1) ∨ (u = t.2.1 ∧ v = t.2.2) ∨
      (u = t.2.2 ∧ v = t.1) then 1
  else if (v = t.1 ∧ u = t.2.1) ∨ (v = t.2.1 ∧ u = t.2.2) ∨
      (v = t.2.2 ∧ u = t.1) then -1
  else 0

def edgeMultiplicity {n m : ℕ} (ts : Fin m → Triangle n)
    (state : Fin m → Fin 3) (u v : Fin n) : ℕ :=
  ∑ i, if state i ≠ 0 ∧ u ∈ vertices (ts i) ∧ v ∈ vertices (ts i) then 1 else 0

def boundaryCoefficient {n m : ℕ} (ts : Fin m → Triangle n)
    (state : Fin m → Fin 3) (u v : Fin n) : ℤ :=
  ∑ i, orientation (state i) * edgeSign (ts i) u v

/-- The actual oriented face family supplies these finite hypotheses:
at most two faces at each edge, opposite orientations at a shared edge,
and all edges of one selected directed ring survive in its boundary. -/
def RingInput {n m : ℕ} (ts : Fin m → Triangle n) (state : Fin m → Fin 3) : Prop :=
  (∀ i : Fin n, boundaryCoefficient ts state i (finRotate n i) = 1) ∧
  ∀ u v : Fin n, u ≠ v →
    edgeMultiplicity ts state u v ≤ 2 ∧
      -1 ≤ boundaryCoefficient ts state u v ∧
      boundaryCoefficient ts state u v ≤ 1

/-- Present triangles are exactly the fan from one vertex, in the same
cyclic order as the input ring. -/
def IsFan {n m : ℕ} (ts : Fin m → Triangle n) (state : Fin m → Fin 3) : Prop :=
  ∃ pivot : Fin n, ∀ j : Fin m,
    state j ≠ 0 ↔ ∃ k : Fin (n - 2),
      vertices (ts j) = {pivot, (finRotate n)^[k.val + 1] pivot,
        (finRotate n)^[k.val + 2] pivot}

instance {n m : ℕ} (ts : Fin m → Triangle n) (state : Fin m → Fin 3) :
    Decidable (RingInput ts state) := by
  unfold RingInput
  infer_instance

instance {n m : ℕ} (ts : Fin m → Triangle n) (state : Fin m → Fin 3) :
    Decidable (IsFan ts state) := by
  unfold IsFan
  infer_instance

def triangles4 : Fin 4 → Triangle 4 := ![
  (0,1,2), (0,1,3), (0,2,3), (1,2,3)]

def triangles5 : Fin 10 → Triangle 5 := ![
  (0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4),
  (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

private theorem triangles4_slots_gate : ∀ f : Finset (Fin 4), f.card = 3 →
    (∃ j : Fin 4, vertices (triangles4 j) = f) ∧
      (∀ j k : Fin 4, vertices (triangles4 j) = f →
        vertices (triangles4 k) = f → j = k) := by
  decide +kernel

private theorem triangles5_slots_gate : ∀ f : Finset (Fin 5), f.card = 3 →
    (∃ j : Fin 10, vertices (triangles5 j) = f) ∧
      (∀ j k : Fin 10, vertices (triangles5 j) = f →
        vertices (triangles5 k) = f → j = k) := by
  decide +kernel

/-- The slots are all and only the three-element vertex sets.  These small
identity checks allow actual faces to be transferred without a second table. -/
theorem triangles4_slots (f : Finset (Fin 4)) (hf : f.card = 3) :
    ∃! j, vertices (triangles4 j) = f := by
  obtain ⟨⟨j, hj⟩, hu⟩ := triangles4_slots_gate f hf
  exact ⟨j, hj, fun k hk => hu k j hk hj⟩

theorem triangles5_slots (f : Finset (Fin 5)) (hf : f.card = 3) :
    ∃! j, vertices (triangles5 j) = f := by
  obtain ⟨⟨j, hj⟩, hu⟩ := triangles5_slots_gate f hf
  exact ⟨j, hj, fun k hk => hu k j hk hj⟩

private theorem ringInput4_gate : ∀ code : Fin (3 ^ 4),
    RingInput triangles4 (finFunctionFinEquiv.symm code) →
      IsFan triangles4 (finFunctionFinEquiv.symm code) := by
  native_decide

/-- The finite gate ranges over all four possible triangle slots, including
both possible orientations and the absent state. -/
theorem ringInput4_isFan (state : Fin 4 → Fin 3)
    (h : RingInput triangles4 state) : IsFan triangles4 state := by
  have hg : RingInput triangles4 state → IsFan triangles4 state := by
    simpa only [Equiv.symm_apply_apply] using ringInput4_gate (finFunctionFinEquiv state)
  exact hg h

end DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
