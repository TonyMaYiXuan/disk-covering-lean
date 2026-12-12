module

public import DiskCovering.Energy.Analytic.TriangleCapacitySeam
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle

@[expose] public section

/-!
An angular bound for an actual endpoint in a real disk.  The center has a
lower radial bound and the endpoint an upper radial bound.  Both bounds
belong to the same two points; the saturated cap and the triangle body are
proved directly from the rod, including the tangency seam.
-/

namespace DiskCovering.Energy.Analytic.RadialEndpointCapacity
open Geometry.Basic (dot dot_comm length length_sq sqDist_eq sqNorm)

open DiskCovering.Energy.Analytic.TriangleCapacity
noncomputable section

def profile (u d : ℝ) : ℝ := if u ^ 2 ≤ d ^ 2 + 1 then cap u else e u d

theorem cosine_mono_outer {u U d : ℝ} (hu : 1 < u) (hd : 0 < d)
    (hdu : d ^ 2 ≤ u ^ 2 - 1) (huU : u ≤ U) : cosine u d ≤ cosine U d := by
  have hu0 : 0 < u := by linarith
  have hU : 0 < U := hu0.trans_le huU
  have hprod : 0 ≤ (U - u) * (u * U - d ^ 2 + 1) := by
    apply mul_nonneg (sub_nonneg.mpr huU)
    have hh := mul_le_mul_of_nonneg_left huU hu0.le
    nlinarith
  unfold cosine
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * d * u)
    (by positivity : 0 < 2 * d * U)).mpr
  have hid : (U ^ 2 + d ^ 2 - 1) * (2 * d * u) -
      (u ^ 2 + d ^ 2 - 1) * (2 * d * U) =
      2 * d * ((U - u) * (u * U - d ^ 2 + 1)) := by ring
  have hh := mul_nonneg (by positivity : 0 ≤ 2 * d) hprod
  linarith

theorem cosine_antitone_inner {u d D : ℝ} (hu : 0 < u) (hd : 0 < d)
    (hdD : d ≤ D) (hDu : D ^ 2 ≤ u ^ 2 - 1) : cosine u D ≤ cosine u d := by
  have hD : 0 < D := hd.trans_le hdD
  have hprod : 0 ≤ (D - d) * (u ^ 2 - 1 - D * d) := by
    apply mul_nonneg (sub_nonneg.mpr hdD)
    have hh := mul_le_mul_of_nonneg_left hdD hD.le
    nlinarith
  unfold cosine
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * D * u)
    (by positivity : 0 < 2 * d * u)).mpr
  have hid : (u ^ 2 + d ^ 2 - 1) * (2 * D * u) -
      (u ^ 2 + D ^ 2 - 1) * (2 * d * u) =
      2 * u * ((D - d) * (u ^ 2 - 1 - D * d)) := by ring
  have hh := mul_nonneg (by positivity : 0 ≤ 2 * u) hprod
  linarith

theorem cosine_rod {r : ℝ} {w x : Point} (hr : 0 < r)
    (hw : 0 < length w) (hx : 0 < length x) (hrod : sqDist x w ≤ r ^ 2) :
    cosine (length w / r) (length x / r) ≤ dot w x / (length w * length x) := by
  have he : cosine (length w / r) (length x / r) =
      (length w ^ 2 + length x ^ 2 - r ^ 2) / (2 * length w * length x) := by
    unfold cosine
    field_simp [hr.ne', hw.ne', hx.ne']
  rw [he]
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * length w * length x)
    (mul_pos hw hx)).mpr
  have hd : length w ^ 2 + length x ^ 2 - 2 * dot w x ≤ r ^ 2 := by
    rw [length_sq, length_sq, dot_comm w x]
    simpa only [sqDist_eq, add_comm] using hrod
  have hp := mul_le_mul_of_nonneg_right hd (mul_pos hw hx).le
  nlinarith

theorem profile_le_cap {u d : ℝ} (hu : 1 < u) (hd : 0 < d)
    (hphysical : u ≤ d + 1) : profile u d ≤ cap u := by
  unfold profile
  split_ifs with h
  · exact le_rfl
  · exact DiskCovering.Energy.Analytic.TriangleCapacity.e_le_cap ⟨hu, hd, by linarith, hphysical⟩

theorem profile_mono_radius {u d D : ℝ} (hu : 1 < u) (hd : 0 < d)
    (hphysical : u ≤ d + 1) (hdD : d ≤ D) : profile u d ≤ profile u D := by
  by_cases hD : u ^ 2 ≤ D ^ 2 + 1
  · change profile u d ≤ (if u ^ 2 ≤ D ^ 2 + 1 then cap u else e u D)
    rw [ite_eq_left hD]
    exact profile_le_cap hu hd hphysical
  · have hdd : d ^ 2 ≤ D ^ 2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hdD) (show 0 ≤ D + d by linarith)
      nlinarith
    have hd' : ¬u ^ 2 ≤ d ^ 2 + 1 := by linarith
    simp only [profile, ite_eq_right hD, ite_eq_right hd']
    have hc := cosine_antitone_inner (by linarith : 0 < u) hd hdD (by linarith)
    exact div_le_div_of_nonneg_right (Real.arccos_le_arccos hc) Real.pi_pos.le

theorem rod_angle_cap {r : ℝ} {w x : Point} (hr : 0 ≤ r)
    (hwr : r < length w) (hrod : sqDist x w ≤ r ^ 2) :
    Geometry.Basic.VectorAngle.angle w x ≤ Real.arcsin (r / length w) := by
  have hw : 0 < length w := lt_of_le_of_lt hr hwr
  have hx := Geometry.Rod.AngularWitness.endpoint_length_pos hr hwr hrod
  have hproj := Geometry.Rod.AngularWitness.rod_projection hr hwr hrod
  have hcos : Real.cos (Real.arcsin (r / length w)) ≤ dot w x / (length w * length x) := by
    apply (le_div_iff₀ (mul_pos hw hx)).mpr
    rw [dot_comm w x]
    nlinarith
  have ha0 : 0 ≤ Real.arcsin (r / length w) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg hr hw.le)
  have haπ : Real.arcsin (r / length w) ≤ Real.pi :=
    (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])
  unfold Geometry.Basic.VectorAngle.angle
  have hh := Real.arccos_le_arccos hcos
  rwa [Real.arccos_cos ha0 haπ] at hh

/-- Both radial inputs may be inequalities, so the theorem directly
consumes the original staircase cell's upper endpoint. -/
theorem endpoint {r u d : ℝ} {w x : Point}
    (hr : 0 < r) (hu : 1 < u) (hd : 0 < d)
    (hw : r * u ≤ length w) (hx : length x ≤ r * d)
    (hrod : sqDist x w ≤ r ^ 2) :
    Geometry.Basic.VectorAngle.angle w x / Real.pi ≤ profile u d := by
  have hwr : r < length w := by nlinarith
  have hw0 : 0 < length w := hr.trans hwr
  have hx0 := Geometry.Rod.AngularWitness.endpoint_length_pos hr.le hwr hrod
  have hu0 : 0 < u := by linarith
  by_cases hcap : u ^ 2 ≤ d ^ 2 + 1
  · rw [profile, ite_eq_left hcap]
    have hratio : r / length w ≤ 1 / u := by
      apply (div_le_div_iff₀ hw0 hu0).mpr
      nlinarith
    exact div_le_div_of_nonneg_right
      ((rod_angle_cap hr.le hwr hrod).trans (Real.arcsin_le_arcsin hratio)) Real.pi_pos.le
  · rw [profile, ite_eq_right hcap]
    have hbody : d ^ 2 ≤ u ^ 2 - 1 := by linarith
    have he : 0 < length x / r := div_pos hx0 hr
    have he_le : length x / r ≤ d := (div_le_iff₀ hr).mpr (by nlinarith)
    have hu_le : u ≤ length w / r := (le_div_iff₀ hr).mpr (by nlinarith)
    have he2 : (length x / r) ^ 2 ≤ u ^ 2 - 1 := by
      have hh := mul_nonneg (sub_nonneg.mpr he_le) (show 0 ≤ d + length x / r by positivity)
      nlinarith
    have hc := (cosine_antitone_inner hu0 he he_le hbody).trans
      ((cosine_mono_outer hu he he2 hu_le).trans (cosine_rod hr hw0 hx0 hrod))
    exact div_le_div_of_nonneg_right (Real.arccos_le_arccos hc) Real.pi_pos.le

theorem pair {r u d e : ℝ} {w x y : Point}
    (hr : 0 < r) (hu : 1 < u) (hd : 0 < d) (he : 0 < e)
    (hw : r * u ≤ length w) (hx : length x ≤ r * d) (hy : length y ≤ r * e)
    (hxrod : sqDist x w ≤ r ^ 2) (hyrod : sqDist y w ≤ r ^ 2) :
    Geometry.Basic.AngleIncrement.signedIncrement x y / (2 * Real.pi) ≤
      (profile u d + profile u e) / 2 := by
  have hwr : r < length w := by nlinarith
  have hw0 : 0 < length w := hr.trans hwr
  have hx0 := Geometry.Rod.AngularWitness.endpoint_length_pos hr.le hwr hxrod
  have hy0 := Geometry.Rod.AngularWitness.endpoint_length_pos hr.le hwr hyrod
  have hwsq : r ^ 2 < sqNorm w := by
    rw [← length_sq]
    nlinarith
  have htel := Geometry.Basic.AngleIncrement.signedIncrement_common_disk hwsq hxrod hyrod
  change Geometry.Basic.AngleIncrement.signedIncrement x y =
    Geometry.Basic.AngleIncrement.signedIncrement w y - Geometry.Basic.AngleIncrement.signedIncrement w x at htel
  have hxcap := endpoint hr hu hd hw hx hxrod
  have hycap := endpoint hr hu he hw hy hyrod
  have hxabs := SupportCapacity.AngleIncrement.abs_signedIncrement hw0 hx0
  have hyabs := SupportCapacity.AngleIncrement.abs_signedIncrement hw0 hy0
  have hangle : Geometry.Basic.AngleIncrement.signedIncrement x y ≤
      Geometry.Basic.VectorAngle.angle w x + Geometry.Basic.VectorAngle.angle w y := by
    have hxlow := neg_abs_le (Geometry.Basic.AngleIncrement.signedIncrement w x)
    have hyhigh := le_abs_self (Geometry.Basic.AngleIncrement.signedIncrement w y)
    rw [hxabs] at hxlow
    rw [hyabs] at hyhigh
    linarith
  have hxbound := (div_le_iff₀ Real.pi_pos).mp hxcap
  have hybound := (div_le_iff₀ Real.pi_pos).mp hycap
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  nlinarith

end
end DiskCovering.Energy.Analytic.RadialEndpointCapacity
