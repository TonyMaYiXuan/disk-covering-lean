module

public import DiskCovering.N9.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N9.Lower.Classification.Preparation
import DiskCovering.N9.Lower.Classification.WheelLower
import DiskCovering.Proof.FixedWheelExclusion

/-!
Complete source-level 9-disk lower-bound assembly.

The only input is the original `covers` predicate for arbitrary actual centers
and a smaller radius. Normalization, the boundary count, absence of outer
triples, real central vertices, genuine support-edge cone packing, actual
outer-ray orientation and the clockwise arc table are supplied by proofs in
the imported modules. No wheel/classification/angle/area hypothesis is added.
-/

namespace DiskCovering.N9.Lower
open Classification (strict_cover_normalized_wheel_class wheelGeometry_impossible)
open Root (radius radius_coarse_bounds)
open DiskCovering.Proof (NoStrictCover no_strict_cover_of_wheel)

/-- Every 9-disk covering must have radius at least the optimal radius. -/
public theorem no_strict_cover : NoStrictCover 9 radius :=
  no_strict_cover_of_wheel radius_coarse_bounds.2 strict_cover_normalized_wheel_class
    wheelGeometry_impossible

end DiskCovering.N9.Lower
