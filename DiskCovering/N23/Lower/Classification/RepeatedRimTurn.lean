module

public import DiskCovering.N23.Lower.Classification.ShortPatchSignedRim
public import DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison
public import DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice

@[expose] public section

/-! Two successive ORIGINAL rim turns with one actual support owner
are merged inside that same owner's radius-2U disk. The three original
points have one strict half-plane, so the signed turns telescope before
the common-owner H0 bound and its same-arc E comparison are consumed.
The two inside faces need not be normal root faces.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem original_owner_edge {i : Fin D.centralBoundary.size} {v : Fin D.m}
    (hv : v∈(D.centralBoundary.outsideFace i).val) :
    sqDist (D.center (D.boundary.owner (D.supportOwner i))) (D.center v)≤(2*U)^2 := by
  have ho : D.boundary.owner (D.supportOwner i)∈(D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hl:=D.face_edge_length (D.centralBoundary.outsideFace i) ho hv
  have hs:=length_sq (vsub (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  have hn:=length_nonneg
    (vsub (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  change (length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
    (D.center v)))^2=sqDist _ _ at hs
  nlinarith [D.rho_lt,U_pos]

/-- The bound refers to exactly the two adjacent original rim edges
and their common original boundary owner. No N/P relabeling occurs.
-/
theorem repeated_rim_turn_bound (i : Fin D.centralBoundary.size)
    (he : D.supportOwner i=D.supportOwner (finRotate D.centralBoundary.size i)) :
    rimTurn D i+rimTurn D (finRotate D.centralBoundary.size i)≤
      pricedEnvelope .E U 0 ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))+1/15 := by
  let p:=D.center (D.centralBoundary.vertex i)
  let s:=D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))
  let q:=D.center (D.centralBoundary.vertex
    (finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)))
  let o:=D.center (D.boundary.owner (D.supportOwner i))
  let a:=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)
  have hp : sqDist o p≤(2*U)^2 := by
    apply original_owner_edge
    rw [D.support_face_vertices]
    simp
  have hs : sqDist o s≤(2*U)^2 := by
    apply original_owner_edge
    rw [D.support_face_vertices]
    simp
  have hq : sqDist o q≤(2*U)^2 := by
    have hh:=original_owner_edge D (i:=finRotate D.centralBoundary.size i)
      (v:=D.centralBoundary.vertex
        (finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)))
      (by rw [D.support_face_vertices];simp)
    rw [←he] at hh
    exact hh
  have hT : 3<radialT U a:=D.owner_radius_gt_three (D.supportOwner i)
  have ho : U*radialT U a≤length o:=D.owner_radius_lower (D.supportOwner i)
  have hg:=DiskCovering.N23.Lower.Geometry.NNGeometry.two_turn_bound U_pos hT hp hs hq ho
  have hphase:=DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem (show 0<2*U by linarith [U_pos]) p q
  have hmax:=DiskCovering.N23.Lower.Geometry.NNEnvelope.H_maximum (T:=radialT U a) (η:=0)
    (by linarith : 2<radialT U a) (by norm_num) (by simp)
    (DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U p q) hphase
  simp only [mul_zero,zero_mul,sub_zero] at hmax
  have hcompare:=DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison.zero_repeated_le_normal
    (D.physical_arc (D.supportOwner i))
  change DiskCovering.N23.Lower.Geometry.NNEnvelope.H 0 (radialT U a)≤pricedEnvelope .E U 0 a+1/15 at hcompare
  exact (hg.trans hmax).trans hcompare

theorem repeated_rim_turn_coarse (i : Fin D.centralBoundary.size)
    (he : D.supportOwner i=D.supportOwner (finRotate D.centralBoundary.size i)) :
    rimTurn D i+rimTurn D (finRotate D.centralBoundary.size i)≤
      DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.normalCost+
        DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.price*((gapCap : ℝ)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))+1/15 := by
  have hpair:=repeated_rim_turn_bound D i he
  have hline:=DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice.normal_envelope_bound
    (D.physical_arc (D.supportOwner i))
  linarith only [hpair,hline]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
