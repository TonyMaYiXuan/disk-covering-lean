module

public import DiskCovering.N23.Lower.Classification.Incidence
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiWinding

@[expose] public section

namespace DiskCovering.N23.Classification

open scoped BigOperators

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

abbrev ActualAngularCycle (D : StrictVoronoiCover) :=
  RadialStrictVoronoiCover.ActualAngularCycle D

theorem coreRadius_pos : 0 < D.coreRadius :=
  D.coreRadius_pos_of_third D.rho_third

theorem core_carrier (x : Point) (hx : length x ≤ D.coreRadius) :
    ∃ f : D.Face, f ∈ D.IIIfaces ∧ x ∈ D.faceCarrier f :=
  D.core_carrier_of_third D.rho_third x hx

theorem actual_angular_cycle_exists : Nonempty D.ActualAngularCycle :=
  D.actual_angular_cycle_exists_of_third D.rho_third

theorem actual_cycle_winding (C : D.ActualAngularCycle) :
    2 * Real.pi ≤ ∑ i : Fin C.cycle.length,
      AngularHolonomy.signedAngle (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) :=
  C.origin_angular_lower_explicit_of_third D.rho_third

end StrictVoronoiCover
end DiskCovering.N23.Classification
