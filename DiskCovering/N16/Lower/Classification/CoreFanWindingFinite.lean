module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

@[expose] public section

/-! Only the orientations of the two/three present core fan triangles
need checking. Edge coefficients must have one consistent ring direction. -/

namespace DiskCovering.N16.Lower.Classification

open Geometry.FiniteComplex.FiniteTriangleFan
open Geometry.FiniteComplex.FiniteDirectedCycles
open Function

def coreFanState4 (a b : Fin 3) : Fin 4 → Fin 3 := ![a,0,b,0]
def coreFanState5 (a b c : Fin 3) : Fin 10 → Fin 3 := ![a,0,0,b,0,c,0,0,0,0]
def coreFanTemplate4 : Finset (Finset (Fin 4)) :=
  {vertices (triangles4 0), vertices (triangles4 2)}
def coreFanTemplate5 : Finset (Finset (Fin 5)) :=
  {vertices (triangles5 0), vertices (triangles5 3), vertices (triangles5 5)}

theorem coreFanTemplate4_mem (j : Fin 4) :
    vertices (triangles4 j) ∈ coreFanTemplate4 ↔ j = 0 ∨ j = 2 := by
  fin_cases j <;> decide +kernel

theorem coreFanTemplate5_mem (j : Fin 10) :
    vertices (triangles5 j) ∈ coreFanTemplate5 ↔ j = 0 ∨ j = 3 ∨ j = 5 := by
  fin_cases j <;> decide +kernel

def coreFanCoefficientBounds {n m : ℕ} (ts : Fin m → Triangle n)
    (state : Fin m → Fin 3) : Prop :=
  ∀ u v : Fin n, -1 ≤ boundaryCoefficient ts state u v ∧
    boundaryCoefficient ts state u v ≤ 1

/-- The full oriented edge coefficients, including all diagonals, are
precisely one forward ring or its reverse. -/
def coreFanRingCoefficients {n m : ℕ} (ts : Fin m → Triangle n)
    (state : Fin m → Fin 3) : Prop :=
  (∀ u v : Fin n, boundaryCoefficient ts state u v =
    if v = finRotate n u then 1 else if u = finRotate n v then -1 else 0) ∨
  (∀ u v : Fin n, boundaryCoefficient ts state u v =
    if v = finRotate n u then -1 else if u = finRotate n v then 1 else 0)

instance {n m : ℕ} (ts : Fin m → Triangle n) (state : Fin m → Fin 3) :
    Decidable (coreFanCoefficientBounds ts state) := by
  unfold coreFanCoefficientBounds
  infer_instance

instance {n m : ℕ} (ts : Fin m → Triangle n) (state : Fin m → Fin 3) :
    Decidable (coreFanRingCoefficients ts state) := by
  unfold coreFanRingCoefficients
  infer_instance

/-- Only 9 and 27 orientation assignments respectively, with no graph
enumeration and no coordinates or external decision in the checker. -/
theorem coreFan_winding_gate :
    (∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
      coreFanCoefficientBounds triangles4 (coreFanState4 a b) →
      coreFanRingCoefficients triangles4 (coreFanState4 a b)) ∧
    (∀ a b c : Fin 3, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      coreFanCoefficientBounds triangles5 (coreFanState5 a b c) →
      coreFanRingCoefficients triangles5 (coreFanState5 a b c)) := by
  native_decide

theorem coreFanState4_eq (state : Fin 4 → Fin 3) (h1 : state 1 = 0) (h3 : state 3 = 0) :
    state = coreFanState4 (state 0) (state 2) := by
  funext j
  fin_cases j <;> simp [coreFanState4,h1,h3]

theorem coreFanState5_eq (state : Fin 10 → Fin 3)
    (h1 : state 1 = 0) (h2 : state 2 = 0) (h4 : state 4 = 0)
    (h6 : state 6 = 0) (h7 : state 7 = 0) (h8 : state 8 = 0) (h9 : state 9 = 0) :
    state = coreFanState5 (state 0) (state 3) (state 5) := by
  funext j
  fin_cases j <;> simp [coreFanState5,h1,h2,h4,h6,h7,h8,h9]

end DiskCovering.N16.Lower.Classification
