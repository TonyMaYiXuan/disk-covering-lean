module

public import DiskCovering.N22.Upper.Collar
public import DiskCovering.Geometry.Wheel.RegularWheelUpper

@[expose] public section

/-! Complete coverage of the unit disk by the actual twenty-two centers. -/

namespace DiskCovering.N22.Upper
open Root (angleRotation anchorOwners anchors bCenter bCenter_wrap bIndex centers_bIndex centers_mIndex centers_zero cosHalf cosHalf_pos cosHalf_sq_gt faceLabels_binding faces halfAngle halfAngle_unit mIndex nextSector orbit orbit_anchorAfter orbit_local_present radius_pos radius_sq_lt_one radius_sq_mul_denominator sectorIndex sectorIndex_binding sinHalf sinHalf_pos)
open Geometry.Basic (Rotation length length_sq sqNorm sqNorm_pos sqNorm_scale vsmul)
noncomputable section
open DiskCovering.N22.Root.Construction Geometry.UnitDiskVoronoi

private theorem polar_inverse_rotation (t u θ : ℝ) :
    (angleRotation θ).inverse.apply (vsmul t (boundaryPoint u))=
      (t*Real.cos (2*Real.pi*u-θ),t*Real.sin (2*Real.pi*u-θ)) := by
  apply Prod.ext <;>
    simp [angleRotation,Geometry.Basic.Rotation.inverse,Geometry.Basic.Rotation.apply,vsmul,boundaryPoint,
      Real.cos_sub,Real.sin_sub] <;> ring

/-- A regular seven-way partition is only used on the fixed target disk;
no partition or symmetry of competing coverings is assumed. -/
theorem covers22 : covers 22 centers radius := by
  refine ⟨radius_pos.le,?_⟩
  intro p hp
  by_cases hp0 : p=(0,0)
  · refine ⟨0,?_⟩
    rw [hp0, show centers 0 = (0,0) from centers_zero]
    simpa [sqDist] using sq_nonneg radius
  · let t : ℝ := length p
    have ht : 0<t := by
      dsimp [t,length]
      exact Real.sqrt_pos.mpr (sqNorm_pos p hp0)
    have ht2 : t^2=sqNorm p := length_sq p
    let u : Point := vsmul (1/t) p
    have hu : sqNorm u=1 := by
      dsimp [u]
      rw [sqNorm_scale,←ht2]
      field_simp [ht.ne']
    obtain ⟨v,hv,hvu⟩ := exists_boundary_turn_param hu
    have hpolar : p=vsmul t (boundaryPoint v) := by
      rw [hvu]
      apply Prod.ext <;> dsimp [u,vsmul] <;> field_simp [ht.ne']
    obtain ⟨j,hj0,hj1⟩ := Geometry.Wheel.RegularWheel.exists_turn_cell (by norm_num : 0<7) hv.1 hv.2
    let θ : ℝ := 2*(j.val:ℝ)*halfAngle
    let δ : ℝ := 2*Real.pi*v-θ
    let q : Point := (angleRotation θ).inverse.apply p
    have hδ0 : 0≤δ := by
      have hh := mul_le_mul_of_nonneg_left hj0 (by positivity : 0≤2*Real.pi)
      dsimp [δ,θ,halfAngle]
      nlinarith [hh]
    have hδ1 : δ≤2*halfAngle := by
      have hh := mul_le_mul_of_nonneg_left hj1 (by positivity : 0≤2*Real.pi)
      dsimp [δ,θ,halfAngle]
      nlinarith [hh]
    have hsectorpi : 2*halfAngle≤Real.pi := by
      dsimp [halfAngle]
      nlinarith [Real.pi_pos]
    have hq : q=(t*Real.cos δ,t*Real.sin δ) := by
      dsimp [q]
      rw [hpolar,polar_inverse_rotation]
    have hqunit : inUnitDisk q :=
      ((angleRotation θ).inverse.inUnitDisk_apply p).2 hp
    have hqy : 0≤q.2 := by
      rw [hq]
      exact mul_nonneg ht.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (hδ1.trans hsectorpi))
    have hwedge : 0≤2*cosHalf*sinHalf*q.1-(2*cosHalf^2-1)*q.2 := by
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi
        (sub_nonneg.mpr hδ1)
        (show 2*halfAngle-δ≤Real.pi by linarith)
      have he : 2*cosHalf*sinHalf*q.1-(2*cosHalf^2-1)*q.2=
          t*Real.sin (2*halfAngle-δ) := by
        rw [hq]
        conv_rhs => rw [Real.sin_sub,Real.sin_two_mul,Real.cos_two_mul]
        dsimp [cosHalf,sinHalf]
        ring
      rw [he]
      exact mul_nonneg ht.le hs
    obtain ⟨k,hk⟩ := full_sector_covered halfAngle_unit cosHalf_pos sinHalf_pos radius_pos
      cosHalf_sq_gt radius_sq_mul_denominator radius_sq_lt_one hqunit hqy hwedge
    obtain ⟨i,hi⟩ := orbit_local_present j k
    refine ⟨i,?_⟩
    rw [DiskCovering.N22.centers, hi]
    have hd := (angleRotation θ).sqDist_apply q (localCenters cosHalf sinHalf radius k)
    have hback : (angleRotation θ).apply q=p := (angleRotation θ).apply_inverse p
    rw [hback] at hd
    exact hd.le.trans hk

theorem feasible22 : feasible 22 radius := ⟨centers,covers22⟩

theorem optimalRadius_le : optimalRadius 22 ≤ radius :=
  csInf_le (feasible_bddBelow 22) feasible22

def faceWitness (f : Fin 28) : Point :=
  orbit (f.val/4)
    (witness cosHalf sinHalf radius ⟨f.val%4,Nat.mod_lt _ (by norm_num)⟩)

/-- Every entry of the actual 28-face table has the advertised same-root
circumcenter.  `faceLabels_binding` identifies the table with the offline certificate generator. -/
theorem faceWitness_exact (f : Fin 28) (k : Fin 3) :
    sqDist (faceWitness f) (centers (faces f k))=radius^2 := by
  let j : Fin 7 := ⟨f.val/4,by have := f.isLt; omega⟩
  let t : Fin 4 := ⟨f.val%4,Nat.mod_lt _ (by norm_num)⟩
  change sqDist (orbit j.val (witness cosHalf sinHalf radius t))
    (centers (sectorIndex j (localFace t k)))=radius^2
  rw [DiskCovering.N22.centers, sectorIndex_binding]
  change sqDist ((angleRotation (2*(j.val:ℝ)*halfAngle)).apply
      (witness cosHalf sinHalf radius t))
    ((angleRotation (2*(j.val:ℝ)*halfAngle)).apply
      (localCenters cosHalf sinHalf radius (localFace t k)))=radius^2
  rw [Geometry.Basic.Rotation.sqDist_apply]
  exact localFace_witness halfAngle_unit radius t k

/-- The actual fourteen anchors all lie on the target unit circle. -/
theorem anchors_unit (e : Fin 14) : sqNorm (anchors e)=1 := by
  unfold anchors
  split_ifs
  · change sqNorm ((angleRotation _).apply (anchor cosHalf sinHalf radius))=1
    rw [Geometry.Basic.Rotation.sqNorm_apply]
    exact anchor_norm halfAngle_unit radius_sq_mul_denominator
  · change sqNorm ((angleRotation _).apply (anchorBefore cosHalf sinHalf radius))=1
    rw [Geometry.Basic.Rotation.sqNorm_apply]
    exact anchorBefore_norm halfAngle_unit radius_sq_mul_denominator

/-- Each actual anchor belongs to the two centers named by its boundary edge.
This ties the analytic cap witnesses to the original fourteen owner pairs. -/
theorem anchors_touch (e : Fin 14) :
    sqDist (anchors e) (centers (anchorOwners e).1)=radius^2 ∧
      sqDist (anchors e) (centers (anchorOwners e).2)=radius^2 := by
  let j : Fin 7 := ⟨e.val/2,by have := e.isLt; omega⟩
  by_cases he : e.val%2=0
  · have ha : anchors e=orbit j.val (anchor cosHalf sinHalf radius) := by
      simp [anchors,he,j]
    have ho : anchorOwners e=(bIndex j,mIndex j) := by simp [anchorOwners,he,j]
    rw [ha,ho]
    simp only [DiskCovering.N22.centers, centers_bIndex, centers_mIndex]
    constructor
    · change sqDist ((angleRotation _).apply (anchor cosHalf sinHalf radius))
        ((angleRotation _).apply (b0 cosHalf radius))=radius^2
      rw [Geometry.Basic.Rotation.sqDist_apply]
      exact anchor_dist_b halfAngle_unit radius
    · change sqDist ((angleRotation _).apply (anchor cosHalf sinHalf radius))
        ((angleRotation _).apply (mid cosHalf sinHalf radius))=radius^2
      rw [Geometry.Basic.Rotation.sqDist_apply]
      exact anchor_dist_m halfAngle_unit radius
  · have ha : anchors e=orbit (j.val+1) (anchorBefore cosHalf sinHalf radius) := by
      simp [anchors,he,j]
    have ho : anchorOwners e=(mIndex j,bIndex (nextSector j)) := by simp [anchorOwners,he,j]
    rw [ha,ho]
    simp only [DiskCovering.N22.centers, centers_bIndex, centers_mIndex]
    constructor
    · rw [←orbit_anchorAfter]
      change sqDist ((angleRotation _).apply (anchorAfter cosHalf sinHalf radius))
        ((angleRotation _).apply (mid cosHalf sinHalf radius))=radius^2
      rw [Geometry.Basic.Rotation.sqDist_apply]
      exact anchorAfter_dist_m halfAngle_unit radius
    · have hb : bCenter (nextSector j).val=bCenter (j.val+1) :=
        bCenter_wrap (j.val+1) (by omega)
      rw [hb]
      change sqDist ((angleRotation _).apply (anchorBefore cosHalf sinHalf radius))
        ((angleRotation _).apply (b0 cosHalf radius))=radius^2
      rw [Geometry.Basic.Rotation.sqDist_apply]
      exact anchorBefore_dist_b halfAngle_unit radius

end
end DiskCovering.N22.Upper
