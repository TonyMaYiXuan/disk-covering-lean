module

public import DiskCovering.N19.Lower.Scalar.FGConcavity
public import DiskCovering.N19.Lower.Scalar.CapacityGap
public import DiskCovering.N19.Lower.Scalar.JointCapacity
public import DiskCovering.N19.Lower.Scalar.StrictBudget

@[expose] public section

/-!
The actual shared scalar foundation for N19.  Every field refers to the
unique radius and the actual RawCircle.  No filling theorem, geometric
construction goal, or finite-check assumption is an argument of `actual`.
-/

namespace DiskCovering.N19.Scalar.Foundation

open DiskCovering.N19.Model
noncomputable section

theorem actual : ScalarBase where
  A_pos := BasicBounds.A_pos
  A_lt := BasicBounds.A_lt
  A_precise := BasicBounds.A_precise
  F_nonneg := fun _ ha => FGConcavity.F_nonneg ha
  F_antitone := FGConcavity.F_antitone
  F_concave := FGConcavity.F_concave
  F_tangent := fun _ ha => FGConcavity.F_tangent ha
  G_loss := CapacityGap.G_loss
  F_zero := BasicBounds.F_zero
  joint_capacity := JointCapacity.joint_capacity
  strict_budget := StrictBudget.strict_budget
    (fun _ ha => FGConcavity.F_tangent ha)
    CapacityGap.G_loss
    JointCapacity.joint_capacity

end
end DiskCovering.N19.Scalar.Foundation
