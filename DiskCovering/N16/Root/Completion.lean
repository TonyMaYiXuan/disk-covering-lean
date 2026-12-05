module

public import DiskCovering.N16.Root.Stress

@[expose] public section

/-! The fixed-root geometry and one high-precision residual certificate supply
both original root facts. The public exit matches the N11 root interface. -/

namespace DiskCovering.N16.Root

theorem rootGoal : RootGoal :=
  ⟨Stress.rootFiniteFacts_actual,
    Root.Balance.root_balance_facts Stress.rootFiniteFacts_actual⟩

end DiskCovering.N16.Root
