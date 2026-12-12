module

public import DiskCovering.N21.Lower.Classification.BoundaryBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiWinding
public import DiskCovering.N21.Lower.Classification.AngularBoundary

@[expose] public section

/-!
Move the constructed angular cycle from its generic central anchor to the
fixed origin.  Every edge stays outside the positive central disk, so its
principal angular increment varies continuously during this move.  Closed
finite holonomy excludes the intermediate value `pi`.  Connectedness then
preserves positivity, and integrality gives an angular sum at least `2*pi`.

The capacity argument needs this lower bound; no unnecessary Jordan upper
bound on the integer winding number is used here.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.Rod.AngularHolonomy Geometry.Basic.VectorAngle Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ}

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem anchor_inner : length C.anchor < 1-3*D.rho :=
  C.anchor_inner_of_third (D.rho_third hR)

include hR in
theorem origin_angular_lower :
    2*Real.pi ≤ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycleAngularSum D) C.cycle (0,0) :=
  C.origin_angular_lower_of_third (D.rho_third hR)

include hR in
theorem origin_angular_lower_explicit :
    2*Real.pi ≤ ∑ i : Fin C.cycle.length,
      signedAngle (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) :=
  C.origin_angular_lower_explicit_of_third (D.rho_third hR)

end ActualAngularCycle

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
