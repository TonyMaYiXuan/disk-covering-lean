module

public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.N22.Lower.Residual.ScalarBudget

@[expose] public section

/-!
# Actual endpoint angle bounds for radial rectangle certificates

The input is a genuine disk contact `sqDist w y ≤ b²`.  The radius and
endpoint length are those of the same two coordinate points.  The two
certificate branches are the non-saturated cosine-law bound and the free
disk sine bound.  No sampled maximum or unproved derivative is assumed.
-/

namespace DiskCovering.N22.Lower.Residual.BallEndpoint
open Geometry.Basic (dot length length_nonneg length_sq sqNorm)

open Geometry.Basic.VectorAngle

noncomputable section

def cosLaw (R b d : ℝ) : ℝ := (R ^ 2 + d ^ 2 - b ^ 2) / (2 * R * d)

theorem cosine_law (w y : Point) :
    sqDist w y = length w ^ 2 + length y ^ 2 -
      2 * length w * length y * Real.cos (angle w y) := by
  have hid : sqDist w y = sqNorm w + sqNorm y - 2 * dot w y := by
    unfold sqDist sqNorm dot
    ring
  rw [hid, ← length_sq, ← length_sq, gram w y]
  ring

theorem angle_le_of_cos_le {w y : Point} {theta : ℝ}
    (htheta : 0 ≤ theta ∧ theta ≤ Real.pi)
    (hcos : Real.cos theta ≤ Real.cos (angle w y)) : angle w y ≤ theta := by
  by_contra hh
  have hs := Real.cos_lt_cos_of_nonneg_of_le_pi htheta.1 (angle_mem_Icc w y).2
    (lt_of_not_ge hh)
  linarith

theorem cosLaw_mono_radius {R S b d : ℝ}
    (hR : 0 < R) (hd : 0 < d) (hRS : R ≤ S) (hsat : d ^ 2 ≤ R ^ 2 + b ^ 2) :
    cosLaw R b d ≤ cosLaw S b d := by
  have hS : 0 < S := lt_of_lt_of_le hR hRS
  have hprod : R ^ 2 ≤ R * S := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hRS)]
  have hnum : 0 ≤ (S - R) * (R * S - d ^ 2 + b ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hRS) (by linarith)
  have hid : cosLaw S b d - cosLaw R b d =
      (S - R) * (R * S - d ^ 2 + b ^ 2) / (2 * R * S * d) := by
    unfold cosLaw
    field_simp [ne_of_gt hR, ne_of_gt hS, ne_of_gt hd]
    ring
  have hh : 0 ≤ cosLaw S b d - cosLaw R b d := by
    rw [hid]
    exact div_nonneg hnum (by positivity)
  linarith

theorem cosLaw_antitone_endpoint {R b d D : ℝ}
    (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D) (hsat : D ^ 2 ≤ R ^ 2 - b ^ 2) :
    cosLaw R b D ≤ cosLaw R b d := by
  have hD : 0 < D := lt_of_lt_of_le hd hdD
  have hprod : d * D ≤ D ^ 2 := by
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hdD)]
  have hnum : 0 ≤ (D - d) * (R ^ 2 - b ^ 2 - d * D) :=
    mul_nonneg (sub_nonneg.mpr hdD) (by linarith)
  have hid : cosLaw R b d - cosLaw R b D =
      (D - d) * (R ^ 2 - b ^ 2 - d * D) / (2 * R * d * D) := by
    unfold cosLaw
    field_simp [ne_of_gt hR, ne_of_gt hd, ne_of_gt hD]
    ring
  have hh : 0 ≤ cosLaw R b d - cosLaw R b D := by
    rw [hid]
    exact div_nonneg hnum (by positivity)
  linarith

theorem endpoint_angle_le_cosine {w y : Point} {R b D theta : ℝ}
    (hR : 0 < R) (hw : R ≤ length w) (hy : 0 < length y)
    (hyD : length y ≤ D) (hcontact : sqDist w y ≤ b ^ 2)
    (hsat : D ^ 2 ≤ R ^ 2 - b ^ 2)
    (htheta : 0 ≤ theta ∧ theta ≤ Real.pi)
    (hcos : Real.cos theta ≤ cosLaw R b D) : angle w y ≤ theta := by
  have hw0 : 0 < length w := lt_of_lt_of_le hR hw
  have hlen : length y ^ 2 ≤ R ^ 2 - b ^ 2 := by
    have hD : 0 < D := lt_of_lt_of_le hy hyD
    nlinarith
  have hfirst := cosLaw_antitone_endpoint hR hy hyD hsat
  have hsecond := cosLaw_mono_radius hR hy hw (by nlinarith [sq_nonneg b])
  have hactual : cosLaw (length w) b (length y) ≤ Real.cos (angle w y) := by
    rw [cosLaw]
    apply (div_le_iff₀ (by positivity : 0 < 2 * length w * length y)).mpr
    have h := cosine_law w y
    nlinarith
  exact angle_le_of_cos_le htheta (hcos.trans (hfirst.trans (hsecond.trans hactual)))

theorem endpoint_angle_lt_pi_div_two {w y : Point} {b : ℝ}
    (hb : 0 ≤ b) (hw : b < length w) (hy : 0 < length y)
    (hcontact : sqDist w y ≤ b ^ 2) : angle w y < Real.pi / 2 := by
  have hw0 : 0 < length w := lt_of_le_of_lt hb hw
  have hnum : 0 < length w ^ 2 + length y ^ 2 - b ^ 2 := by nlinarith
  have hprod : 0 < (2 * length w * length y) * Real.cos (angle w y) := by
    have h := cosine_law w y
    nlinarith
  have hcos : 0 < Real.cos (angle w y) :=
    (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * length w * length y)).mp hprod
  by_contra hh
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi / 2) (angle_mem_Icc w y).2 (le_of_not_gt hh)
  rw [Real.cos_pi_div_two] at hc
  linarith

theorem endpoint_sine_bound {w y : Point} {b : ℝ}
    (hb : 0 ≤ b) (_hw : b < length w) (_hy : 0 < length y)
    (hcontact : sqDist w y ≤ b ^ 2) :
    length w * Real.sin (angle w y) ≤ b := by
  have ha := angle_mem_Icc w y
  have hs : 0 ≤ Real.sin (angle w y) := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
  have hcircle := congrArg (fun x : ℝ => length w ^ 2 * x)
    (Real.sin_sq_add_cos_sq (angle w y))
  have hidentity := cosine_law w y
  have hsq := sq_nonneg (length y - length w * Real.cos (angle w y))
  have hbound : (length w * Real.sin (angle w y)) ^ 2 ≤ b ^ 2 := by
    nlinarith
  have hn : 0 ≤ length w * Real.sin (angle w y) := mul_nonneg (length_nonneg _) hs
  nlinarith

theorem endpoint_angle_le_sine {w y : Point} {R b theta : ℝ}
    (hb : 0 ≤ b) (hR : b < R) (hw : R ≤ length w)
    (hy : 0 < length y) (hcontact : sqDist w y ≤ b ^ 2)
    (htheta : 0 ≤ theta ∧ theta ≤ Real.pi / 2)
    (hsine : b ≤ R * Real.sin theta) : angle w y ≤ theta := by
  have hw' := lt_of_lt_of_le hR hw
  have hangle := endpoint_angle_lt_pi_div_two hb hw' hy hcontact
  have hs := endpoint_sine_bound hb hw' hy hcontact
  have hs0 : 0 ≤ Real.sin (angle w y) := Real.sin_nonneg_of_nonneg_of_le_pi
    (angle_mem_Icc w y).1 (angle_mem_Icc w y).2
  have hm := mul_le_mul_of_nonneg_right hw hs0
  have hR0 : 0 < R := lt_of_le_of_lt hb hR
  have hsin : Real.sin (angle w y) ≤ Real.sin theta := by
    apply (mul_le_mul_iff_left₀ hR0).mp
    linarith
  by_contra hh
  have hstrict := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ theta by linarith [Real.pi_pos, htheta.1]) hangle.le
    (lt_of_not_ge hh)
  linarith

theorem endpoint_radius_lower {w y : Point} {R b : ℝ}
    (hb : 0 ≤ b) (hw : R ≤ length w) (hcontact : sqDist w y ≤ b ^ 2) :
    R - b ≤ length y := by
  have hw0 := length_nonneg w
  have hy0 := length_nonneg y
  have hm := mul_le_mul_of_nonneg_left (Real.cos_le_one (angle w y))
    (show 0 ≤ 2 * length w * length y by positivity)
  have hlaw := cosine_law w y
  have hsq : (length w - length y) ^ 2 ≤ b ^ 2 := by nlinarith
  have hupper : length w - length y ≤ b := by nlinarith
  linarith

/-- The actual short endpoint at the disk containing the origin.  Together
with the free endpoint cap this is the J bound for the same witness `w`. -/
theorem origin_endpoint_angle_le {w x : Point}
    (hw : 2 ≤ length w ^ 2) (hx : 0 < length x)
    (hx1 : length x ≤ 1) (hcontact : sqDist w x ≤ 1) :
    angle w x ≤ Real.arccos (length w / 2) := by
  have hw0 : 0 < length w := by nlinarith [length_nonneg w]
  have hprod := mul_le_mul_of_nonneg_left (Real.cos_le_one (angle w x))
    (show 0 ≤ 2 * length w * length x by positivity)
  have hlaw := cosine_law w x
  have hw2 : length w ≤ 2 := by nlinarith
  have harg : -1 ≤ length w / 2 ∧ length w / 2 ≤ 1 := by constructor <;> linarith
  apply endpoint_angle_le_cosine hw0 le_rfl hx hx1 (by simpa using hcontact)
    (by nlinarith : (1 : ℝ) ^ 2 ≤ length w ^ 2 - 1 ^ 2)
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [Real.cos_arccos harg.1 harg.2]
  unfold cosLaw
  field_simp [ne_of_gt hw0]
  nlinarith

end

end DiskCovering.N22.Lower.Residual.BallEndpoint
