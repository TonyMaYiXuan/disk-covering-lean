module

public import DiskCovering.N8.Root.ExactRoot
public import DiskCovering.Geometry.Wheel.RegularWheelUpper

@[expose] public section

/-!
The explicit 8-disk construction.
The first center is the origin; the remaining 7 centers are the explicit
half-sector regular ring at the same exact radius from Root/ExactRoot.
This is actual real point data, not a discrete certificate or a new radius.
-/

namespace DiskCovering.N8
noncomputable section

public abbrev radius : ℝ := Root.radius

/-- Origin followed by 7 explicit equally spaced half-sector centers. -/
def centers : Fin 8 → Point := Geometry.Wheel.RegularWheel.centers 7 radius

end
end DiskCovering.N8
