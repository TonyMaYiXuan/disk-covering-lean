module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiCarrier
public import DiskCovering.N21.Lower.Classification.IIIBoundary
public import DiskCovering.N21.Lower.Classification.BoundaryBounds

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

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem rho_third : D.rho < 1 / 3 := by
  have hu : (upperRadius : ℝ) < 1 / 3 := by norm_num [upperRadius]
  exact (D.rho_lt.trans_le hR).trans hu

include hR in
theorem coreRadius_pos : 0 < (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius D) :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius_pos_of_third D) (D.rho_third hR)

include hR in
theorem core_carrier (x : Point) (hx : length x ≤ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius D)) :
    ∃ f : D.Face, f ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧ x ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier D) f :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.core_carrier_of_third D) (D.rho_third hR) x hx

include hR in
theorem IIIfaces_nonempty : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).Nonempty :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces_nonempty_of_third D) (D.rho_third hR)

include hR in
theorem actual_supported_cycle_exists : Nonempty D.ActualSupportedCycle :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.actual_supported_cycle_exists_of_third D) (D.rho_third hR)

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
