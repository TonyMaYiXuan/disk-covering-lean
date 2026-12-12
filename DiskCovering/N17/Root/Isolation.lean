module

public import DiskCovering.N17.Root.Binding
public import DiskCovering.N17.Root.Bounds

@[expose] public section

/-! Existence and uniqueness of the actual 81-variable root in the original
10^-90 coordinate box, from the actual finite rational certificate. -/

namespace DiskCovering.N17.Root

theorem rootIdentity : RootIdentityGoal := by
  obtain ⟨z, hz, hu⟩ := Certificate.sound Actual.actual Actual.actual_check
  refine ⟨z, (actual_spec_iff z).mp hz, ?_⟩
  intro w hw
  exact hu w ((actual_spec_iff w).mpr hw)

public theorem root_exists_unique : ∃! z, RootSpec z := rootIdentity

theorem exactRoot_specification : RootSpec exactRoot :=
  exactRoot_spec rootIdentity.exists

theorem exactRoot_unique {z : Fin 81 → ℝ} (hz : RootSpec z) : z = exactRoot :=
  root_unique rootIdentity hz

theorem radius_squared : radius^2 = exactRoot 42 := radius_sq rootIdentity

theorem radius_positive : 0 < radius := radius_pos rootIdentity

end DiskCovering.N17.Root
