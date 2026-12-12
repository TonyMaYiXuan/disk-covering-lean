module

public import DiskCovering.N7.Root.ExactRoot
public import DiskCovering.Geometry.Wheel.RegularWheelUpper

@[expose] public section

/-! The regular wheel at radius one half in the public orientation. -/

namespace DiskCovering.N7

open Geometry.UnitDiskVoronoi

noncomputable section

public abbrev radius : ℝ := Root.radius

/-- Rotate the regular wheel to the orientation of the retained configuration. -/
def centers : Fin 7 → Point := fun i =>
  rotatePoint (-(1 / 12)) (Geometry.Wheel.RegularWheel.centers 6 radius i)

end
end DiskCovering.N7
