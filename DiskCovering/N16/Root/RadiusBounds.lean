module

public import DiskCovering.N16.Root.Radius
public import DiskCovering.N16.Root.Isolation
import DiskCovering.N16.Root.RadiusBox

namespace DiskCovering.N16
open Root (radius radius_positive)

/-- Positivity of the optimal covering radius. -/
public theorem radius_pos : 0 < radius := radius_positive

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.30821980189861784887 ≤ radius ∧
      radius ≤ 0.30821980189861784888 := by
  have hsubset : Exact.Interval.CheckSubset Root.RadiusBox.radiusBounds ⟨0.30821980189861784887, 0.30821980189861784888⟩ := by
    decide +kernel
  have h := Exact.Interval.subset hsubset Root.RadiusBox.radius_mem
  simpa only [Exact.Interval.Contains, Rat.cast_ofScientific] using h

end DiskCovering.N16
