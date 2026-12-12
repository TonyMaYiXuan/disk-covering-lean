module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiSeparation
public import DiskCovering.N21.Lower.Classification.CentralCarrier

@[expose] public section

/-!
The real III boundary stays a positive distance from the origin.

This statement applies to the entire surviving boundary, hence also to
every simple cycle extracted from it.  It uses the actual IIO face on the
other side of each edge.  A point too close to the origin would force that
same face to be III by its common circumcenter disk, a contradiction.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (blend length)

open Geometry.UnitDiskVoronoi
noncomputable section

namespace StrictVoronoiCover

theorem IIIboundary_segment_ne_origin {R : ℝ} (D : StrictVoronoiCover R)
    (hR : R ≤ (upperRadius : ℝ)) (e : Fin D.m × Fin D.m)
    (he : e ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center e.1) (D.center e.2) ≠ (0,0) :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_segment_ne_origin_of_third D) (D.rho_third hR) e he ht0 ht1

namespace ActualSupportedCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualSupportedCycle)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem edge_ne_origin (i : Fin C.cycle.length) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blend t (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≠ (0,0) :=
  C.edge_ne_origin_of_third (D.rho_third hR) i ht0 ht1

include hR in
theorem vertex_ne_origin (i : Fin C.cycle.length) :
    D.center (C.cycle.vertex i) ≠ (0,0) :=
  C.vertex_ne_origin_of_third (D.rho_third hR) i

end ActualSupportedCycle

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
