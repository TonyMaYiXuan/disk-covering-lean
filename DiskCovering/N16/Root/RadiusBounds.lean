module

public import DiskCovering.N16.Root.Radius
import DiskCovering.N16.Root.RadiusBox

namespace DiskCovering.N16

/-- Closed bounds for the optimal radius with the exact atlas endpoints. -/
public theorem radius_bounds :
    0.30821980189861784887 ≤ radius ∧
      radius ≤ 0.30821980189861784888 := by
  have hsubset : Interval.CheckSubset Root.RadiusBox.radiusBounds ⟨0.30821980189861784887, 0.30821980189861784888⟩ := by
    decide +kernel
  have h := Interval.subset hsubset Root.RadiusBox.radius_mem
  simpa only [Interval.Contains, Rat.cast_ofScientific] using h

end DiskCovering.N16
