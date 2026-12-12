module

public import DiskCovering.N9.Root.ExactRoot
public import DiskCovering.Geometry.Wheel.RegularWheelUpper

@[expose] public section

/-!
The explicit 9-disk construction.
The first center is the origin; the remaining 8 centers are the explicit
half-sector regular ring at the same exact radius from Root/ExactRoot.
This is actual real point data, not a discrete certificate or a new radius.
-/

namespace DiskCovering.N9
noncomputable section

public abbrev radius : ℝ := Root.radius

/-- Origin followed by 8 explicit equally spaced half-sector centers. -/
def centers : Fin 9 → Point := Geometry.Wheel.RegularWheel.centers 8 radius

end
end DiskCovering.N9
