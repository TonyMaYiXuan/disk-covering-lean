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

namespace DiskCovering.N22.Classification

open UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem rho_third : D.rho < 1 / 3 := by
  have hu := radius_lt_U
  have hr := D.rho_lt
  linarith

theorem coreRadius_pos : 0 < D.coreRadius :=
  D.coreRadius_pos_of_third D.rho_third

theorem core_carrier (x : Point) (hx : length x ≤ D.coreRadius) :
    ∃ f : D.Face, f ∈ D.IIIfaces ∧ x ∈ D.faceCarrier f :=
  D.core_carrier_of_third D.rho_third x hx

theorem IIIfaces_nonempty : D.IIIfaces.Nonempty :=
  D.IIIfaces_nonempty_of_third D.rho_third

theorem actual_supported_cycle_exists : Nonempty D.ActualSupportedCycle :=
  D.actual_supported_cycle_exists_of_third D.rho_third

end StrictVoronoiCover
end
end DiskCovering.N22.Classification
