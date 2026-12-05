module

public import DiskCovering.N19.Lower.Scalar.CapacityGapData
public import DiskCovering.N19.Lower.Scalar.BasicBounds

@[expose] public section

namespace DiskCovering.N19.Scalar.CapacityGap

open DiskCovering.N19.Model
noncomputable section

/-- The actual N19 G-loss field, with no finite-check or analytic premises. -/
theorem G_loss (a : ℝ) (ha : a ∈ Set.Icc 0 A) : G a < F a + 1 / 14 :=
  CapacityGapCore.sound CapacityGapData.actual_check (BasicBounds.T_bounds ha)

end
end DiskCovering.N19.Scalar.CapacityGap
