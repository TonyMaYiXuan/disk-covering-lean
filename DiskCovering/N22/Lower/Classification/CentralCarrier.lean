module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiCarrier
public import DiskCovering.N22.Lower.Classification.IIIBoundary

@[expose] public section

/-!
A genuine central carrier in the actual III faces.

The minimizer of a finite affine envelope has the target point in the
convex hull of its actual nearest sites.  Finite convex separation is
proved by minimizing squared distance and moving along a segment.
The descent step uses one open neighborhood for all inactive affine terms.

One or two active sites are extended to an actual face by the shared
interior-cell incidence theorems.  They are not incorrectly declared to be
a three-site vertex.  Consequently a whole positive-radius disk is carried
by the III faces, even when the origin lies on a site or an internal edge.
-/

namespace DiskCovering.N22.Lower.Classification
open Root (radius_lt_U)
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem rho_third : D.rho < 1 / 3 := by
  have hu := radius_lt_U
  have hr := D.rho_lt
  linarith

theorem coreRadius_pos : 0 < (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius D) :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius_pos_of_third D) D.rho_third

theorem core_carrier (x : Point) (hx : length x ≤ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius D)) :
    ∃ f : D.Face, f ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧ x ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier D) f :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.core_carrier_of_third D) D.rho_third x hx

theorem IIIfaces_nonempty : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).Nonempty :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces_nonempty_of_third D) D.rho_third

theorem actual_supported_cycle_exists : Nonempty D.ActualSupportedCycle :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.actual_supported_cycle_exists_of_third D) D.rho_third

end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
