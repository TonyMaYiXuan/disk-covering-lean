module

public import DiskCovering.N19.Lower.Energy.Scalar.FGConcavity
public import DiskCovering.N19.Lower.Energy.Scalar.CapacityGap
public import DiskCovering.N19.Lower.Energy.Scalar.JointCapacity
public import DiskCovering.N19.Lower.Energy.Scalar.StrictBudget

@[expose] public section

/-!
The actual shared scalar foundation for N19.  Every field refers to the
unique radius and the actual RawCircle.  No filling theorem, geometric
construction goal, or finite-check assumption is an argument of `actual`.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.Foundation

open Classification.Model
noncomputable section

theorem actual : ScalarBase where
  A_pos := DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_pos
  A_lt := DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt
  A_precise := DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_precise
  F_nonneg := fun _ ha => Model.FGConcavity.F_nonneg ha
  F_antitone := Model.FGConcavity.F_antitone
  F_concave := Model.FGConcavity.F_concave
  F_tangent := fun _ ha => Model.FGConcavity.F_tangent ha
  G_loss := DiskCovering.N19.Lower.Energy.Scalar.CapacityGap.G_loss
  F_zero := DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.F_zero
  joint_capacity := DiskCovering.N19.Lower.Energy.Scalar.JointCapacity.joint_capacity
  strict_budget := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.strict_budget
    (fun _ ha => Model.FGConcavity.F_tangent ha)
    DiskCovering.N19.Lower.Energy.Scalar.CapacityGap.G_loss
    DiskCovering.N19.Lower.Energy.Scalar.JointCapacity.joint_capacity

end
end DiskCovering.N19.Lower.Energy.Scalar.Foundation
