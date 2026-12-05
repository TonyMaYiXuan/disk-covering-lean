module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiAngularCycle
public import DiskCovering.N21.Lower.Classification.CoreSeparation

@[expose] public section

/-!
Finite angular cancellation on the real III boundary.

A generic point is chosen inside the already proved central carrier disk.
Every positively oriented actual triangle contributes zero or one full
turn about this point.  A triangle carrying the point contributes one.
Oppositely oriented internal edges cancel exactly, hence the actual III
boundary has positive total angular increment and contains a simple cycle
with positive angular increment.

This file does not identify positive area with positive winding and does
not invoke an unformalized polygonal Jordan theorem.
-/

namespace DiskCovering.N21.Classification

open UnitDiskVoronoi VectorAngle FiniteDirectedCycles
open scoped BigOperators
noncomputable section

export AngularHolonomy (signedAngle signedAngle_of_pos signedAngle_of_neg signedAngle_swap)

export DiskCovering.VoronoiAngularCancellation (signed_triangle_turn positive_edges_sum leftSide leftSide_convex leftSide_relative)

namespace StrictVoronoiCover

abbrev ActualAngularCycle {R : ℝ} (D : StrictVoronoiCover R) :=
  @RadialStrictVoronoiCover.ActualAngularCycle 21 R D

variable {R : ℝ} (D : StrictVoronoiCover R)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem exists_generic_anchor : ∃ z, D.GenericAnchor z :=
  D.exists_generic_anchor_of_third (D.rho_third hR)

include hR in
theorem IIIboundary_angular_positive {z : Point} (hz : D.GenericAnchor z) :
    0 < ∑ e ∈ D.IIIboundary, D.edgeAngle z e.1 e.2 :=
  D.IIIboundary_angular_positive_of_third (D.rho_third hR) hz

include hR in
theorem actual_angular_cycle_exists : Nonempty D.ActualAngularCycle :=
  D.actual_angular_cycle_exists_of_third (D.rho_third hR)


end StrictVoronoiCover
end
end DiskCovering.N21.Classification
