module

public import DiskCovering.N29.Root.ContractionJacobian

@[expose] public section

namespace DiskCovering.N29.Root

/-- The ordered contact KKT system has a unique zero on its closed root box. -/
theorem root_exists_unique : ∃! z : State, InBox z ∧ IsKKT z :=
  Contraction.Jets.isolated_root

end DiskCovering.N29.Root
