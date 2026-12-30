module

public import DiskCovering.N26.Configuration
import DiskCovering.N26.Root.Accepted

namespace DiskCovering.N26.Root

public theorem root_exists_unique : ∃! x, IsRoot x := Tape.root_unique

public theorem coordinates_spec : Root.IsRoot Root.coordinates :=
  Root.coordinates_isRoot Root.Tape.root_unique

public theorem radius_pos : 0 < radius := by
  have hbox := abs_le.mp (coordinates_spec.1 (2 : Fin 3))
  have hlo := hbox.1
  norm_num [Root.midpoint, Root.halfWidth] at hlo
  exact Real.sqrt_pos.mpr (by linarith)

end DiskCovering.N26.Root
