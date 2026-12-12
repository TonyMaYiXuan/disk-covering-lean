module

public import DiskCovering.N10.Root.ExactRoot
public import DiskCovering.Geometry.Wheel.RegularWheelUpper

@[expose] public section

/-!
The explicit 10-disk construction.
The first center is the origin; the remaining 9 centers are the explicit
half-sector regular ring at the same exact radius from Root/ExactRoot.
This is actual real point data, not a discrete certificate or a new radius.
-/

namespace DiskCovering.N10
noncomputable section

public abbrev radius : ℝ := Root.radius

/-- Origin followed by 9 explicit equally spaced half-sector centers. -/
def centers : Fin 10 → Point := Geometry.Wheel.RegularWheel.centers 9 radius

end
end DiskCovering.N10
