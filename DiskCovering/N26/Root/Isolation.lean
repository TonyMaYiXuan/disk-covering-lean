module

public import DiskCovering.N26.Root.Accepted
public import DiskCovering.N26.Configuration
public import DiskCovering.N26.Lower.Exact.Threshold

@[expose] public section

namespace DiskCovering.N26.Root
open Lower.Exact (workingUpper workingUpper_pos)

public theorem root_exists_unique : ∃! x, IsRoot x := Tape.root_unique

theorem coordinates_spec : Root.IsRoot Root.coordinates :=
  Root.coordinates_isRoot Root.Tape.root_unique

theorem radius_pos : 0 < radius := by
  have hbox := abs_le.mp (coordinates_spec.1 (2 : Fin 3))
  have hlo := hbox.1
  norm_num [Root.midpoint,Root.halfWidth] at hlo
  exact Real.sqrt_pos.mpr (by linarith)

theorem radius_lt_workingUpper : radius < workingUpper := by
  have hbox := abs_le.mp (coordinates_spec.1 (2 : Fin 3))
  obtain ⟨hlo,hhi⟩ := hbox
  norm_num [Root.midpoint,Root.halfWidth] at hlo hhi
  apply (Real.sqrt_lt' workingUpper_pos).mpr
  norm_num [workingUpper]
  linarith

theorem radius_le_workingUpper : radius ≤ workingUpper := radius_lt_workingUpper.le

end DiskCovering.N26.Root
