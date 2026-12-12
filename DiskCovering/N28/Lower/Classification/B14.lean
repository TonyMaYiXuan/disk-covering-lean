module

public import DiskCovering.N28.Lower.Classification.OwnerJensen
public import DiskCovering.N28.Lower.Classification.OwnerAreaData
public import DiskCovering.N28.Lower.Classification.OwnerAreaSemantics

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.B14
open Root (upperRadius upperRadiusQ)

open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Radial.BoundaryCenterWinding Energy.SupportCapacity DiskCovering.N28.Lower.Classification.OwnerConvexity

noncomputable section
local notation "U" => upperRadius

private theorem Upos : 0 < U := by norm_num [upperRadius,upperRadiusQ]
private theorem Usmall : U ≤ 1/4 := by norm_num [upperRadius,upperRadiusQ]
private theorem U17 : 17*U^2 ≤ 1 := by norm_num [upperRadius,upperRadiusQ]
private theorem Uhalf : U < 1/2 := by linarith [Usmall]

private theorem regular_value :
    3/8 < 7 * areaTerm U (1/14) - 30 * Real.sqrt 3 := by
  simpa [upperRadius] using (DiskCovering.N28.Lower.Classification.OwnerArea.gap_14.trans_eq (DiskCovering.N28.Lower.Classification.OwnerArea.gap_eq _ _ _ _ (by norm_num [upperRadiusQ])))

theorem exclude {n : ℕ} (hn28 : n ≤ 28) {c : Fin n → Point} (C : BoundaryCycle c)
    (hn : NormalizedCover c U) (hB : C.count=14) : False := by
  have harea := DiskCovering.N28.Lower.Classification.OwnerJensen.area_le_faces C hn Upos U17 Usmall
  have hcard := Geometry.Radial.BoundaryFaceOrientation.face_count C hn Uhalf
  have h40 : (voronoiFaces c).card ≤ 40 := by omega
  have h40' : ((voronoiFaces c).card : ℝ) ≤ 40 := by exact_mod_cast h40
  have h := harea.trans (mul_le_mul_of_nonneg_right h40'
    (by positivity : 0 ≤ 3*Real.sqrt 3/4))
  rw [hB] at h
  norm_num at h
  linarith only [h,regular_value]

end
end DiskCovering.N28.Lower.Classification.B14
