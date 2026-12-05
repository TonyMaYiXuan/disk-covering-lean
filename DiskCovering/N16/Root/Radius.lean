module

public import DiskCovering.N16.Root.Definition

@[expose] public section

namespace DiskCovering.N16

open DiskCovering.N16.Root
open Root
noncomputable section

/-- The small-disk radius of the actual imported stationary root. -/
def radius : ℝ := exactRoot.radius

namespace Root

theorem radius_positive : 0 < radius := exactRoot.radius_positive

theorem ExactRoot.radius_mul_R (root : ExactRoot) : root.radius*root.R = 1 := by
  change (1/root.R)*root.R = 1
  exact div_mul_cancel₀ _ root.R_positive.ne'

theorem ExactRoot.radius_lt_one (root : ExactRoot) : root.radius < 1 :=
  root.radius_lt_force_upper.trans (by norm_num)

theorem radius_lt_one : radius < 1 := exactRoot.radius_lt_one

end Root
end
end DiskCovering.N16
