module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.Exact.Root.DifferenceContraction
public import DiskCovering.N16.Lower.Classification.CaseRealization

@[expose] public section

namespace DiskCovering.N16.Lower.Residual.Forest
open Exact.Root (DifferenceBounds)

open DiskCovering.N16.Lower.Classification
noncomputable section

/-- The active-coordinate difference matrix, without a second numeric copy. -/
def caseDifferenceMatrix (k : Fin 176)
    (i j : Fin (Classification.Input.caseBoundary k)) : ℝ :=
  caseDifference k
    ⟨i.val, lt_of_lt_of_le i.isLt (case_boundary_le_sixteen k)⟩
    ⟨j.val, lt_of_lt_of_le j.isLt (case_boundary_le_sixteen k)⟩

theorem case_boundary_difference_bounds (k : Fin 176) (u : Fin 16 → ℝ)
    (h : CaseAngularDomain k u) :
    DifferenceBounds (caseDifferenceMatrix k) (caseBoundaryRestriction k u) := by
  intro i j
  exact h.2.2
    ⟨i.val, lt_of_lt_of_le i.isLt (case_boundary_le_sixteen k)⟩
    ⟨j.val, lt_of_lt_of_le j.isLt (case_boundary_le_sixteen k)⟩ i.isLt j.isLt

end
end DiskCovering.N16.Lower.Residual.Forest
