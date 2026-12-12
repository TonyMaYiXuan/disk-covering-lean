module

public import DiskCovering.N10.Lower.Classification.ActualOuterFaces
public import DiskCovering.N10.Lower.Classification.Inner.WheelLower
public import DiskCovering.Geometry.Radial.RadialWheelTransport

@[expose] public section

/-!
The zero-ear branch of an actual nine-boundary-owner cover.  The empty
complete outer-face family gives the required Voronoi triple exclusion;
the strict wheel geometry is then extracted from the same covering data.
-/

namespace DiskCovering.N10.Lower.Classification.Ear
open DiskCovering.N10.Lower.Classification.Inner (wheelGeometry_impossible)
open Root (radius radius_coarse_bounds)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
open DiskCovering.N10.Lower.Classification.ActualOuterFaces

noncomputable section

private theorem wheel_impossible_of_count_eq_nine {k : ℕ} {hk : 0 < k}
    (hk9 : k = 9) (D : DiskCovering.Geometry.Wheel.FiniteWheelArea.WheelData k)
    (hD : DiskCovering.Geometry.Wheel.FiniteWheelArea.WheelGeometry D hk radius) : False := by
  subst k
  exact wheelGeometry_impossible D hD

theorem zero_ear_impossible {centers : Fin 10 → Point} {σ : ℝ}
    (C : BoundaryCycle centers) (hcount : C.count = 9)
    (h : NormalizedCover centers radius)
    (hc : covers 10 centers σ) (hσ : σ < radius)
    (central : Fin 10) (hlabels : ∀ j, j ∈ unitBoundaryCells centers ↔ j ≠ central)
    (hempty : outerFaces C hcount = ∅) : False := by
  have hnoTriple :=
    empty_outer_faces_no_voronoi_triple C hcount h central hlabels hempty
  obtain ⟨D, hD⟩ := normalized_wheel_geometry C h radius_coarse_bounds.2 hc hσ
    central hlabels hnoTriple
  exact wheel_impossible_of_count_eq_nine hcount D hD

end
end DiskCovering.N10.Lower.Classification.Ear
