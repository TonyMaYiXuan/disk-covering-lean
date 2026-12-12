module

public import DiskCovering.N18.Lower.Classification.PhysicalArc
public import DiskCovering.Geometry.Rod.AngularWitness

@[expose] public section

/-! Actual direction shadows of actual II edges. Both ends use the same
Voronoi-face witness. The J bound keeps the identity of the origin-covering
endpoint; it is not an independent scalar resource for each edge. -/

namespace DiskCovering.N18.Lower.Classification.StrictInput
open Root (origin_capacity_radius_domain thresholdU thresholdU_lt_half thresholdU_pos)
open Geometry.Basic (length length_le_of_sq_le length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N18.Lower.Classification.Capacity Geometry.Basic.VectorAngle Geometry.Rod.AngularWitness Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

variable {R : ℝ} (P : StrictInput R)

def edgeShadow (x y : Fin P.diagram.m) : ℝ :=
  angle (P.diagram.center x) (P.diagram.center y) / (2 * Real.pi)

theorem edgeShadow_symm (x y : Fin P.diagram.m) :
    P.edgeShadow x y = P.edgeShadow y x := by
  unfold edgeShadow
  rw [angle_symm]

theorem face_rods_U (f : P.Face) {x : Fin P.diagram.m} (hx : x ∈ f.val) :
    sqDist (P.diagram.center x) (P.facePoint f) ≤ (thresholdU : ℝ) ^ 2 := by
  have he : sqDist (P.diagram.center x) (P.facePoint f) =
      sqDist (P.facePoint f) (P.diagram.center x) := by
    unfold sqDist
    ring
  rw [he]
  have hrod := P.face_rods f hx
  have hr := P.rho_nonneg
  have hb := P.below_threshold
  have hU := thresholdU_pos
  nlinarith

/-- The radial lower bound is tied to the owner of this exact face. -/
theorem face_radial_lower (i : Fin P.boundary.count) (f : P.Face)
    (hi : P.boundary.owner i ∈ f.val) :
    (thresholdU : ℝ) * (scaledRadius (P.arc i) - 1) ≤ length (P.facePoint f) := by
  let c := P.diagram.center (P.boundary.owner i)
  let w := P.facePoint f
  have hrod : length (vsub c w) ≤ (thresholdU : ℝ) :=
    length_le_of_sq_le thresholdU_pos.le (P.face_rods_U f hi)
  have htri := length_vsub_triangle c w (0, 0)
  have hzero (p : Point) : vsub p (0, 0) = p := by ext <;> simp [vsub]
  rw [hzero c, hzero w] at htri
  have hrad := P.owner_radial_lower i
  change (thresholdU : ℝ) * scaledRadius (P.arc i) ≤ length c at hrad
  change (thresholdU : ℝ) * (scaledRadius (P.arc i) - 1) ≤ length w
  linarith

theorem face_length_gt_U (i : Fin P.boundary.count) (f : P.Face)
    (hi : P.boundary.owner i ∈ f.val) :
    (thresholdU : ℝ) < length (P.facePoint f) := by
  have ht := (P.arc_in_F_domain i).2.2.2.1
  have hprod := mul_lt_mul_of_pos_left (show 1 < scaledRadius (P.arc i) - 1 by
    linarith) thresholdU_pos
  have hlower := P.face_radial_lower i f hi
  nlinarith

theorem face_inverse_ratio_le (i : Fin P.boundary.count) (f : P.Face)
    (hi : P.boundary.owner i ∈ f.val) :
    (thresholdU : ℝ) / length (P.facePoint f) ≤ (scaledRadius (P.arc i) - 1)⁻¹ := by
  have ht := (P.arc_in_F_domain i).2.2.2.1
  have hw := thresholdU_pos.trans (P.face_length_gt_U i f hi)
  have hoff : 0 < scaledRadius (P.arc i) - 1 := by linarith
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ hw hoff).2
  simpa only [one_mul] using P.face_radial_lower i f hi

theorem ordinary_shadow (i : Fin P.boundary.count) (f : P.Face)
    (x y : Fin P.diagram.m) (hi : P.boundary.owner i ∈ f.val)
    (hx : x ∈ f.val) (hy : y ∈ f.val) :
    P.edgeShadow x y ≤ value .F (P.arc i) := by
  have ha := common_witness_angle thresholdU_pos.le (P.face_length_gt_U i f hi)
    (P.face_rods_U f hx) (P.face_rods_U f hy)
  have hasin := Real.arcsin_le_arcsin (P.face_inverse_ratio_le i f hi)
  have hnorm : value .F (P.arc i) * (2 * Real.pi) =
      2 * Real.arcsin ((scaledRadius (P.arc i) - 1)⁻¹) := by
    dsimp [value]
    field_simp [ne_of_gt Real.pi_pos]
  unfold edgeShadow
  apply (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).2
  rw [hnorm]
  linarith

/-- A boundary point, its owner, and this face witness form a path of two
actual radius-rho rods. This proves the stronger radial condition needed in
the asymmetric origin-endpoint estimate. -/
theorem face_radial_two_rods (i : Fin P.boundary.count) (f : P.Face)
    (hi : P.boundary.owner i ∈ f.val) :
    1 - 2 * (thresholdU : ℝ) ≤ length (P.facePoint f) := by
  let q := boundaryPoint (P.boundary.turns i.castSucc)
  let c := P.diagram.center (P.boundary.owner i)
  let w := P.facePoint f
  have hq : length q = 1 := by
    change Real.sqrt (sqNorm q) = 1
    rw [boundaryPoint_sqNorm]
    norm_num
  have hqc : length (vsub q c) ≤ P.rho := length_le_of_sq_le P.rho_nonneg
    (cell_distance_le P.diagram.cover (P.boundary.arc_endpoints i).1)
  have hcw : length (vsub c w) ≤ P.rho := by
    rw [length_vsub_swap c w]
    exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hi)
  have htri1 := length_vsub_triangle q c (0, 0)
  have htri2 := length_vsub_triangle c w (0, 0)
  have hzero (p : Point) : vsub p (0, 0) = p := by ext <;> simp [vsub]
  rw [hzero q, hzero c, hq] at htri1
  rw [hzero c, hzero w] at htri2
  change 1 - 2 * (thresholdU : ℝ) ≤ length w
  linarith [P.below_threshold]

theorem face_squared_radial_lower (i : Fin P.boundary.count) (f : P.Face)
    (hi : P.boundary.owner i ∈ f.val) :
    2 * (thresholdU : ℝ) ^ 2 ≤ sqNorm (P.facePoint f) := by
  have hlow := P.face_radial_two_rods i f hi
  have hpos : 0 < 1 - 2 * (thresholdU : ℝ) := by
    have := thresholdU_lt_half
    linarith
  have hprod := mul_self_le_mul_self hpos.le hlow
  have hbudget := origin_capacity_radius_domain.2
  rw [← length_sq (P.facePoint f)]
  nlinarith

/-- A J shadow uses this particular origin disk x and this particular face.
The same x can therefore be carried into both of its incident circle edges. -/
theorem origin_shadow (i : Fin P.boundary.count) (f : P.Face)
    (x y : Fin P.diagram.m) (hi : P.boundary.owner i ∈ f.val)
    (hx : x ∈ f.val) (hy : y ∈ f.val)
    (horigin : sqNorm (P.diagram.center x) ≤ P.rho ^ 2) :
    P.edgeShadow x y ≤ value .J (P.arc i) := by
  let w := P.facePoint f
  let z := P.diagram.center x
  have hzo : length z ≤ P.rho := length_le_of_sq_le P.rho_nonneg horigin
  have hzw : length (vsub w z) ≤ P.rho :=
    length_le_of_sq_le P.rho_nonneg (P.face_rods f hx)
  have htri := length_vsub_triangle w z (0, 0)
  have hzero (p : Point) : vsub p (0, 0) = p := by ext <;> simp [vsub]
  rw [hzero w, hzero z] at htri
  have hw2 : length w ≤ 2 * (thresholdU : ℝ) := by linarith [P.below_threshold]
  have hzoU : length z ≤ (thresholdU : ℝ) := hzo.trans P.below_threshold.le
  have ha := origin_witness_angle thresholdU_pos (P.face_length_gt_U i f hi)
    hw2 (P.face_squared_radial_lower i f hi) hzoU
    (P.face_rods_U f hx) (P.face_rods_U f hy)
  have hasin := Real.arcsin_le_arcsin (P.face_inverse_ratio_le i f hi)
  have hquot : (scaledRadius (P.arc i) - 1) / 2 ≤
      length w / (2 * (thresholdU : ℝ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) thresholdU_pos)).2
    have hrad := P.face_radial_lower i f hi
    change (thresholdU : ℝ) * (scaledRadius (P.arc i) - 1) ≤ length w at hrad
    nlinarith
  have hacos := Real.antitone_arccos hquot
  have hnorm : value .J (P.arc i) * (2 * Real.pi) =
      Real.arccos ((scaledRadius (P.arc i) - 1) / 2) +
      Real.arcsin ((scaledRadius (P.arc i) - 1)⁻¹) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    dsimp [value]
    field_simp [ne_of_gt Real.pi_pos]
    ring
  unfold edgeShadow
  apply (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).2
  rw [hnorm]
  linarith

theorem ordinary_shadow_and_domain (i : Fin P.boundary.count) (f : P.Face)
    (x y : Fin P.diagram.m) (hi : P.boundary.owner i ∈ f.val)
    (hx : x ∈ f.val) (hy : y ∈ f.val) :
    P.arc i ∈ domain .F ∧ P.edgeShadow x y ≤ value .F (P.arc i) :=
  ⟨P.arc_in_F_domain i, P.ordinary_shadow i f x y hi hx hy⟩

theorem origin_shadow_and_domain (i : Fin P.boundary.count) (f : P.Face)
    (x y : Fin P.diagram.m) (hi : P.boundary.owner i ∈ f.val)
    (hx : x ∈ f.val) (hy : y ∈ f.val)
    (horigin : sqNorm (P.diagram.center x) ≤ P.rho ^ 2) :
    P.arc i ∈ domain .J ∧ P.edgeShadow x y ≤ value .J (P.arc i) :=
  ⟨P.arc_in_J_domain_of_origin_face i f x hi hx horigin,
    P.origin_shadow i f x y hi hx hy horigin⟩

end
end DiskCovering.N18.Lower.Classification.StrictInput
