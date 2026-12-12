module

public import DiskCovering.N19.Lower.Energy.Scalar.CapacityGapData
public import DiskCovering.N19.Lower.Energy.Scalar.BasicBounds

@[expose] public section

namespace DiskCovering.N19.Lower.Energy.Scalar.CapacityGap

open Classification.Model
noncomputable section

/-- The actual N19 G-loss field, with no finite-check or analytic premises. -/
theorem G_loss (a : ℝ) (ha : a ∈ Set.Icc 0 A) : G a < F a + 1 / 14 :=
  DiskCovering.N19.Lower.Energy.Scalar.CapacityGapCore.sound DiskCovering.N19.Lower.Energy.Scalar.CapacityGapData.actual_check (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha)

end
end DiskCovering.N19.Lower.Energy.Scalar.CapacityGap
