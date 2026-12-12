module

public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
meta import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

@[expose] public section

/-! Boundary multiplicities for the shared four- and five-vertex fan
classification.  The computation depends only on the finite triangle
slots, so consumers retain their own actual-face correspondence. -/

namespace DiskCovering.N17.Lower.Geometry.FiniteTriangleFan
open DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan (Triangle triangles4 triangles5 vertices)

open scoped BigOperators

def fanMultiplicity {n t : ℕ} (slots : Fin t → Triangle n)
    (pivot u v : Fin n) : ℕ :=
  ∑ j, if (∃ k : Fin (n-2), vertices (slots j) =
      {pivot,(finRotate n)^[k.val+1] pivot,(finRotate n)^[k.val+2] pivot}) ∧
      u ∈ vertices (slots j) ∧ v ∈ vertices (slots j) then 1 else 0

theorem fanMultiplicity4_one : ∀ pivot u v : Fin 4, u ≠ v →
    (fanMultiplicity triangles4 pivot u v = 1 ↔
      u = finRotate 4 v ∨ v = finRotate 4 u) := by native_decide

theorem fanMultiplicity5_one : ∀ pivot u v : Fin 5, u ≠ v →
    (fanMultiplicity triangles5 pivot u v = 1 ↔
      u = finRotate 5 v ∨ v = finRotate 5 u) := by native_decide

end DiskCovering.N17.Lower.Geometry.FiniteTriangleFan
