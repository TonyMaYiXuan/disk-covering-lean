module

public import DiskCovering.N23.Lower.Classification.Incidence
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiWinding

@[expose] public section

namespace DiskCovering.N23.Lower.Classification
open Geometry.Basic (length)
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

abbrev ActualAngularCycle (D : StrictVoronoiCover) :=
  Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D

theorem coreRadius_pos : 0 < (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius D) :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius_pos_of_third D) D.rho_third

theorem core_carrier (x : Point) (hx : length x ≤ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius D)) :
    ∃ f : D.Face, f ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧ x ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier D) f :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.core_carrier_of_third D) D.rho_third x hx

theorem actual_angular_cycle_exists : Nonempty D.ActualAngularCycle :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.actual_angular_cycle_exists_of_third D) D.rho_third

theorem actual_cycle_winding (C : D.ActualAngularCycle) :
    2 * Real.pi ≤ ∑ i : Fin C.cycle.length,
      Geometry.Rod.AngularHolonomy.signedAngle (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) :=
  C.origin_angular_lower_explicit_of_third D.rho_third

end StrictVoronoiCover
end DiskCovering.N23.Lower.Classification
