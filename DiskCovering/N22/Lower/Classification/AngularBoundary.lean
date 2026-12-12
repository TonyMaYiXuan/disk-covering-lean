module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiAngularCycle
public import DiskCovering.N22.Lower.Classification.CoreSeparation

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

namespace DiskCovering.N22.Lower.Classification
open Root (radius)
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.UnitDiskVoronoi Geometry.Basic.VectorAngle Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

export Geometry.Rod.AngularHolonomy (signedAngle signedAngle_of_pos signedAngle_of_neg signedAngle_swap)

export Geometry.UnitDiskVoronoi.VoronoiAngularCancellation (signed_triangle_turn positive_edges_sum leftSide leftSide_convex leftSide_relative)

namespace StrictVoronoiCover

abbrev ActualAngularCycle (D : StrictVoronoiCover) :=
  @Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle 22 radius D

variable (D : StrictVoronoiCover)

theorem exists_generic_anchor : ∃ z, (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.GenericAnchor D) z :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.exists_generic_anchor_of_third D) D.rho_third

theorem IIIboundary_angular_positive {z : Point} (hz : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.GenericAnchor D) z) :
    0 < ∑ e ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D), (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.edgeAngle D) z e.1 e.2 :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_angular_positive_of_third D) D.rho_third hz

theorem actual_angular_cycle_exists : Nonempty D.ActualAngularCycle :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.actual_angular_cycle_exists_of_third D) D.rho_third


end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
