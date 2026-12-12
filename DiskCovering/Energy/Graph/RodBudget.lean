module

public import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.Energy.Graph

open scoped BigOperators

/-- A budget on the rods of one actual realization bounds their weighted
contribution. The scale can be constant for squared distances or the length
of a test rod when bounding the work of a harmonic flow. -/
theorem weighted_rod_budget {E : Type*} [Fintype E]
    (weight load scale : E → ℝ) (bound : ℝ)
    (nonneg : ∀ e, 0 ≤ weight e) (rods : ∀ e, load e ≤ bound * scale e) :
    (∑ e, weight e * load e) ≤ bound * ∑ e, weight e * scale e := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  calc
    weight e * load e ≤ weight e * (bound * scale e) :=
      mul_le_mul_of_nonneg_left (rods e) (nonneg e)
    _ = bound * (weight e * scale e) := mul_left_comm _ _ _

end DiskCovering.Energy.Graph
