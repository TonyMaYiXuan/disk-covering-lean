module

public import DiskCovering.N29.Root.Isolation

@[expose] public section

namespace DiskCovering.N29

noncomputable def exactRoot : Root.State := Classical.choose Root.root_exists_unique.exists

theorem exactRoot_spec : Root.InBox exactRoot ∧ Root.IsKKT exactRoot :=
  Classical.choose_spec Root.root_exists_unique.exists

noncomputable def radius : ℝ := exactRoot 29

noncomputable def centers : Fin 29 → Point := Root.center exactRoot

theorem radius_pos_lt_cap : 0 < radius ∧ radius < (Root.cap : ℝ) :=
  Root.radius_window exactRoot_spec.1

end DiskCovering.N29
