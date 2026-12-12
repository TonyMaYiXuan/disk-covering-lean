module

public import DiskCovering.N17.Configuration
public import DiskCovering.N17.Upper.Checker

@[expose] public section

/-! The same-root upper bound in source coordinates and in the public frame. -/

namespace DiskCovering.N17.Upper
open Root (coordinateFrame sourceCenters sourceRoot sourceRoot_box sourceRoot_radius)

theorem source_covers : covers 17 sourceCenters radius := by
  apply Upper.source_cover sourceRoot sourceRoot_box radius Root.radius_positive.le
  · exact sourceRoot_radius.symm
  · exact Root.recovered_rods Root.exactRoot_specification
  · exact Root.recovered_units Root.exactRoot_specification

theorem construction_covers : covers 17 centers radius :=
  (coordinateFrame.covers_apply sourceCenters radius).mpr source_covers


end DiskCovering.N17.Upper
