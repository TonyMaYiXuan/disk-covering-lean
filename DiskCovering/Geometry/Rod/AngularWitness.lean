module

public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Basic.Projection
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-! Angular bounds for two physical endpoints with one common witness.
The asymmetric bound retains one endpoint whose disk contains the origin.
All angles are the actual coordinate-vector angles of VectorAngle. -/

namespace DiskCovering.Geometry.Rod.AngularWitness
open DiskCovering.Geometry.Basic (cross dot dot_comm length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale vsmul vsub)

open Basic.VectorAngle Wheel.WheelTriangleGeometry
noncomputable section

def unitize (p : Point) : Point := vsmul (length p)⁻¹ p

theorem unitize_sqNorm {p : Point} (hp : 0 < length p) : sqNorm (unitize p) = 1 := by
  rw [unitize, sqNorm_scale, ← length_sq]
  field_simp [ne_of_gt hp]

theorem unitize_length {p : Point} (hp : 0 < length p) : length (unitize p) = 1 := by
  rw [length, unitize_sqNorm hp]
  norm_num

theorem unitize_dot (p q : Point) :
    dot (unitize p) (unitize q) = dot p q / (length p * length q) := by
  dsimp [unitize, vsmul, dot]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem unitize_angle {p q : Point} (hp : 0 < length p) (hq : 0 < length q) :
    angle (unitize p) (unitize q) = angle p q := by
  rw [angle, unitize_length hp, unitize_length hq, one_mul, div_one, unitize_dot]
  rfl

private theorem unit_length {p : Point} (hp : sqNorm p = 1) : length p = 1 := by
  rw [length, hp]
  norm_num

/-- Two one-sided direction caps about the same axis give the sum-angle
bound. Signs of the perpendicular components are unrestricted. -/
theorem unit_cap_pair {x y e : Point} {alpha beta : ℝ}
    (hx : sqNorm x = 1) (hy : sqNorm y = 1) (he : sqNorm e = 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ Real.pi / 2)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ Real.pi / 2)
    (hxa : Real.cos alpha ≤ dot e x) (hyb : Real.cos beta ≤ dot e y) :
    angle x y ≤ alpha + beta := by
  have hca : 0 ≤ Real.cos alpha := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], ha1⟩
  have hcb : 0 ≤ Real.cos beta := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], hb1⟩
  have hsa : 0 ≤ Real.sin alpha := Real.sin_nonneg_of_nonneg_of_le_pi
    ha0 (by linarith [Real.pi_pos])
  have hsb : 0 ≤ Real.sin beta := Real.sin_nonneg_of_nonneg_of_le_pi
    hb0 (by linarith [Real.pi_pos])
  have hxe := cross_sq_add_dot_sq e x
  have hye := cross_sq_add_dot_sq e y
  rw [he, hx, mul_one] at hxe
  rw [he, hy, mul_one] at hye
  have hpx : 0 ≤ (dot e x - Real.cos alpha) * (dot e x + Real.cos alpha) :=
    mul_nonneg (sub_nonneg.mpr hxa) (by linarith)
  have hpy : 0 ≤ (dot e y - Real.cos beta) * (dot e y + Real.cos beta) :=
    mul_nonneg (sub_nonneg.mpr hyb) (by linarith)
  have hcx : |cross e x| ≤ Real.sin alpha := by
    nlinarith [Real.sin_sq_add_cos_sq alpha, sq_abs (cross e x), abs_nonneg (cross e x)]
  have hcy : |cross e y| ≤ Real.sin beta := by
    nlinarith [Real.sin_sq_add_cos_sq beta, sq_abs (cross e y), abs_nonneg (cross e y)]
  have hcross : -(Real.sin alpha * Real.sin beta) ≤ cross e x * cross e y := by
    have hp := mul_le_mul hcx hcy (abs_nonneg (cross e y)) hsa
    rw [← abs_mul] at hp
    exact (neg_le_neg hp).trans (neg_abs_le _)
  have hdot := mul_le_mul hxa hyb hcb (hca.trans hxa)
  have hframe : dot e x * dot e y + cross e x * cross e y = dot x y := by
    have hid : dot e x * dot e y + cross e x * cross e y = sqNorm e * dot x y := by
      dsimp [dot, cross, sqNorm]
      ring
    rwa [he, one_mul] at hid
  have hcos : Real.cos (alpha + beta) ≤ Real.cos (angle x y) := by
    have hg := gram x y
    rw [unit_length hx, unit_length hy, one_mul, one_mul] at hg
    rw [Real.cos_add]
    linarith
  by_contra hn
  have hlt : alpha + beta < angle x y := lt_of_not_ge hn
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
    (by linarith : 0 ≤ alpha + beta) (angle_mem_Icc x y).2 hlt
  exact (not_lt_of_ge hcos) hc

theorem cap_pair {x y w : Point} {alpha beta : ℝ}
    (hx : 0 < length x) (hy : 0 < length y) (hw : 0 < length w)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ Real.pi / 2)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ Real.pi / 2)
    (hxa : length x * length w * Real.cos alpha ≤ dot x w)
    (hyb : length y * length w * Real.cos beta ≤ dot y w) :
    angle x y ≤ alpha + beta := by
  have hxu : Real.cos alpha ≤ dot (unitize w) (unitize x) := by
    rw [unitize_dot]
    apply (le_div_iff₀ (mul_pos hw hx)).2
    rw [dot_comm w x]
    nlinarith
  have hyu : Real.cos beta ≤ dot (unitize w) (unitize y) := by
    rw [unitize_dot]
    apply (le_div_iff₀ (mul_pos hw hy)).2
    rw [dot_comm w y]
    nlinarith
  have h := unit_cap_pair (unitize_sqNorm hx) (unitize_sqNorm hy)
    (unitize_sqNorm hw) ha0 ha1 hb0 hb1 hxu hyu
  rwa [unitize_angle hx hy] at h

theorem endpoint_length_pos {x w : Point} {r : ℝ}
    (hr : 0 ≤ r) (hwr : r < length w) (hrod : sqDist x w ≤ r ^ 2) :
    0 < length x := by
  have hd : length (vsub w x) ≤ r := by
    rw [length_vsub_swap]
    exact length_le_of_sq_le hr hrod
  have ht := length_vsub_triangle w x (0, 0)
  have hzero (p : Point) : vsub p (0, 0) = p := by ext <;> simp [vsub]
  rw [hzero w, hzero x] at ht
  linarith

theorem rod_projection {x w : Point} {r : ℝ}
    (hr : 0 ≤ r) (hwr : r < length w) (hrod : sqDist x w ≤ r ^ 2) :
    length x * length w * Real.cos (Real.arcsin (r / length w)) ≤ dot x w := by
  have hw : 0 < length w := lt_of_le_of_lt hr hwr
  have hquot0 : 0 ≤ r / length w := div_nonneg hr hw.le
  have hquot1 : r / length w ≤ 1 := (div_le_iff₀ hw).2 (by linarith)
  have hsin : Real.sin (Real.arcsin (r / length w)) = r / length w :=
    Real.sin_arcsin (by linarith) hquot1
  have hcircle := Real.sin_sq_add_cos_sq (Real.arcsin (r / length w))
  rw [hsin] at hcircle
  have hscale := congrArg (fun z : ℝ => (length w) ^ 2 * z) hcircle
  have hcancel : length w ^ 2 * (r / length w) ^ 2 = r ^ 2 := by
    field_simp [ne_of_gt hw]
  rw [mul_add, hcancel] at hscale
  have hdist : sqDist x w = length x ^ 2 + length w ^ 2 - 2 * dot x w := by
    rw [length_sq, length_sq]
    dsimp [sqDist, sqNorm, dot]
    ring
  have hsquare := sq_nonneg (length x -
    length w * Real.cos (Real.arcsin (r / length w)))
  nlinarith

theorem common_witness_angle {x y w : Point} {r : ℝ}
    (hr : 0 ≤ r) (hwr : r < length w)
    (hx : sqDist x w ≤ r ^ 2) (hy : sqDist y w ≤ r ^ 2) :
    angle x y ≤ 2 * Real.arcsin (r / length w) := by
  have hw : 0 < length w := lt_of_le_of_lt hr hwr
  have ha0 : 0 ≤ Real.arcsin (r / length w) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg hr hw.le)
  have h := cap_pair (endpoint_length_pos hr hwr hx) (endpoint_length_pos hr hwr hy)
    hw ha0 (Real.arcsin_le_pi_div_two _) ha0 (Real.arcsin_le_pi_div_two _)
    (rod_projection hr hwr hx) (rod_projection hr hwr hy)
  linarith

theorem origin_projection {x w : Point} {r : ℝ}
    (hr : 0 < r) (hx : length x ≤ r) (hd : 2 * r ^ 2 ≤ sqNorm w)
    (hrod : sqDist x w ≤ r ^ 2) :
    length x * sqNorm w ≤ 2 * r * dot x w := by
  have hs := length_sq x
  have hs0 := length_nonneg x
  have hprod : 0 ≤ (r - length x) * (sqNorm w - r ^ 2 - r * length x) := by
    apply mul_nonneg (sub_nonneg.mpr hx)
    have hm := mul_le_mul_of_nonneg_left hx hr.le
    nlinarith
  have hdist : sqDist x w = sqNorm x + sqNorm w - 2 * dot x w := by
    dsimp [sqDist, sqNorm, dot]
    ring
  have hbound := mul_le_mul_of_nonneg_left hrod hr.le
  nlinarith

/-- The asymmetric incident-origin bound. Both endpoints use one w, and x
is the particular origin-covering disk; y need not cover the origin. -/
theorem origin_witness_angle {x y w : Point} {r : ℝ}
    (hr : 0 < r) (hwr : r < length w) (hw2 : length w ≤ 2 * r)
    (hdeep : 2 * r ^ 2 ≤ sqNorm w) (hxo : length x ≤ r)
    (hx : sqDist x w ≤ r ^ 2) (hy : sqDist y w ≤ r ^ 2) :
    angle x y ≤ Real.arccos (length w / (2 * r)) + Real.arcsin (r / length w) := by
  have hw : 0 < length w := hr.trans hwr
  have hratio0 : 0 ≤ length w / (2 * r) := by positivity
  have hratio1 : length w / (2 * r) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < 2 * r)).2 (by linarith)
  have hproj := origin_projection hr hxo hdeep hx
  have halpha : length x * length w * Real.cos (Real.arccos (length w / (2 * r))) ≤
      dot x w := by
    rw [Real.cos_arccos (by linarith) hratio1]
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * r)).mp
    have hid : (2 * r) * (length x * length w * (length w / (2 * r))) =
        length x * sqNorm w := by
      rw [← length_sq w]
      field_simp [ne_of_gt hr]
    rw [hid]
    nlinarith
  have hbeta0 : 0 ≤ Real.arcsin (r / length w) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg hr.le hw.le)
  exact cap_pair (endpoint_length_pos hr.le hwr hx) (endpoint_length_pos hr.le hwr hy)
    hw (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr hratio0)
    hbeta0 (Real.arcsin_le_pi_div_two _) halpha (rod_projection hr.le hwr hy)

end
end DiskCovering.Geometry.Rod.AngularWitness
