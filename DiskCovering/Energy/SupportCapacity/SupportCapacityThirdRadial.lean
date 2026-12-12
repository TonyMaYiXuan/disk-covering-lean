module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdAlgebra

@[expose] public section

/-! The *same* normalized radial function on 0 < r < 1/3.  The physical
right endpoint remains in every closed-domain statement.  Derivatives are
only used before that endpoint.  These are not new capacity definitions. -/
namespace DiskCovering.Energy.SupportCapacity.ThirdRadius

open Set

noncomputable section

theorem angle_bounds {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ physicalDomain r) :
    0 ≤ Real.pi*a ∧ Real.pi*a ≤ Real.arcsin r ∧ Real.pi*a < Real.pi/2 := by
  have hlo := mul_nonneg Real.pi_pos.le ha.1
  have hhi : Real.pi*a ≤ Real.arcsin r := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha.2
    simpa only [mul_comm] using h
  exact ⟨hlo, hhi, hhi.trans_lt (Real.arcsin_lt_pi_div_two.2 (by linarith))⟩

theorem trig_bounds {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ physicalDomain r) :
    0 ≤ Real.sin (Real.pi*a) ∧ Real.sin (Real.pi*a) ≤ r ∧
      0 < Real.cos (Real.pi*a) := by
  obtain ⟨hlo,hhi,hhalf⟩ := angle_bounds hr hr3 ha
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*a)
    (Real.arcsin_le_pi_div_two r) hhi
  rw [Real.sin_arcsin (by linarith) (by linarith)] at hs
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos]), hs,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hhalf⟩⟩

theorem root_bounds {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ physicalDomain r) :
    0 ≤ radialRoot r a ∧ radialRoot r a ≤ r ∧
      (radialRoot r a)^2 = r^2-(Real.sin (Real.pi*a))^2 := by
  obtain ⟨hs0,hsr,_⟩ := trig_bounds hr hr3 ha
  have hrad : 0 ≤ r^2-(Real.sin (Real.pi*a))^2 := by nlinarith
  have hq0 : 0 ≤ radialRoot r a := Real.sqrt_nonneg _
  have hq2 : (radialRoot r a)^2 = r^2-(Real.sin (Real.pi*a))^2 := Real.sq_sqrt hrad
  exact ⟨hq0, by nlinarith [sq_nonneg (Real.sin (Real.pi*a))], hq2⟩

theorem radial_equation {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ physicalDomain r) :
    r^2*((radialT r a)^2+2*radialT r a*radialK r a) = 1-r^2 := by
  have hq2 := (root_bounds hr hr3 ha).2.2
  have hc := Real.cos_sq_add_sin_sq (Real.pi*a)
  unfold radialT outerRadius radialK
  field_simp [hr.ne']
  nlinarith

/-- The sharp enough affine bound is uniform in the whole closed domain. -/
theorem radial_bounds {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ physicalDomain r) :
    0 < radialT r a ∧ 0 ≤ radialK r a ∧ radialK r a ≤ 1 ∧
      (8-2*radialK r a)/3 ≤ radialT r a ∧ 2 < radialT r a := by
  obtain ⟨hs0,hsr,hc0⟩ := trig_bounds hr hr3 ha
  obtain ⟨hq0,hqr,hq2⟩ := root_bounds hr hr3 ha
  have hcircle := Real.cos_sq_add_sin_sq (Real.pi*a)
  have hr2 : 9*r^2 < 1 := by
    have hp := mul_pos (sub_pos.mpr hr3) (by linarith : 0 < (1/3:ℝ)+r)
    nlinarith
  have hcq : radialRoot r a < Real.cos (Real.pi*a) := by nlinarith
  have hT : 0 < radialT r a := div_pos (sub_pos.mpr hcq) hr
  have hk0 : 0 ≤ radialK r a := div_nonneg hq0 hr.le
  have hk1 : radialK r a ≤ 1 := (div_le_one hr).2 hqr
  have hfund := radial_equation hr hr3 ha
  have hM : 8 < (radialT r a)^2+2*radialT r a*radialK r a := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (sq_nonneg r)
    rw [hfund] at hm
    nlinarith
  have hsq : (8+radialK r a)^2 ≤ (3*(radialT r a+radialK r a))^2 := by
    nlinarith [sq_nonneg (1-radialK r a)]
  have hlin := nonneg_le_of_sq_le (by linarith : 0 ≤ 8+radialK r a)
    (by positivity : 0 ≤ 3*(radialT r a+radialK r a)) hsq
  have hT2 : 2 < radialT r a := by
    by_contra hn
    have hle : radialT r a ≤ 2 := le_of_not_gt hn
    have hsqT := mul_le_mul hle hle hT.le (by norm_num : (0:ℝ) ≤ 2)
    have hTk := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ 2*radialT r a)
    nlinarith
  exact ⟨hT,hk0,hk1,by linarith,hT2⟩

theorem sine_lt_radius {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha0 : 0 ≤ a) (ha1 : a < maxArc r) : Real.sin (Real.pi*a) < r := by
  have hangle : Real.pi*a < Real.arcsin r := by
    have h := (lt_div_iff₀ Real.pi_pos).mp ha1
    simpa only [mul_comm] using h
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi*a by nlinarith [Real.pi_pos])
    (Real.arcsin_le_pi_div_two r) hangle
  simpa only [Real.sin_arcsin (by linarith : -1 ≤ r) (by linarith : r ≤ 1)] using hs

theorem radicand_pos {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha0 : 0 ≤ a) (ha1 : a < maxArc r) :
    0 < r^2-(Real.sin (Real.pi*a))^2 := by
  have hs0 := (trig_bounds hr hr3 ⟨ha0,ha1.le⟩).1
  have hsr := sine_lt_radius hr hr3 ha0 ha1
  have hp := mul_pos (sub_pos.mpr hsr) (show 0 < r+Real.sin (Real.pi*a) by linarith)
  nlinarith

theorem radial_interior {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ Set.Ioo 0 (maxArc r)) :
    0 < radialK r a ∧ radialK r a < 1 ∧ 0 < radialFirst r a := by
  have hq : 0 < radialRoot r a := Real.sqrt_pos.2 (radicand_pos hr hr3 ha.1.le ha.2)
  have hb := radial_bounds hr hr3 ⟨ha.1.le,ha.2.le⟩
  have haπ := (angle_bounds hr hr3 ⟨ha.1.le,ha.2.le⟩).2.2
  have hs : 0 < Real.sin (Real.pi*a) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ha.1) (by linarith [Real.pi_pos])
  have hq2 := (root_bounds hr hr3 ⟨ha.1.le,ha.2.le⟩).2.2
  have hqr : radialRoot r a < r := by nlinarith
  have hT0 := hb.1
  exact ⟨div_pos hq hr,(div_lt_one hr).2 hqr,by unfold radialFirst; positivity⟩

/-- The normalized lower radial branch is convex and strictly increasing
on its entire closed physical domain. -/
theorem radial_properties {u : ℝ} (hu : 0 < u) (hu' : u < 1/3) :
    ConvexOn ℝ (physicalDomain u) (radialT u) ∧
      StrictMonoOn (radialT u) (physicalDomain u) := by
  have hcont : ContinuousOn (radialT u) (physicalDomain u) := (continuous_radialT u).continuousOn
  have hD (x : ℝ) (hx : x ∈ interior (physicalDomain u)) :
      x ∈ Ioo 0 (maxArc u) := by simpa only [physicalDomain, interior_Icc] using hx
  have hroot (x : ℝ) (hx : x ∈ interior (physicalDomain u)) :=
    radicand_pos hu hu' (hD x hx).1.le (hD x hx).2
  constructor
  · apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont
      (fun x hx => (hasDerivAt_radialT hu.ne' (hroot x hx)).hasDerivWithinAt)
      (fun x hx => (hasDerivAt_radialFirst hu.ne' (hroot x hx)).hasDerivWithinAt)
    intro x hx
    have hxx := hD x hx
    have hmem : x ∈ physicalDomain u := ⟨hxx.1.le, hxx.2.le⟩
    have hT := (radial_bounds hu hu' hmem).1
    have hc := (trig_bounds hu hu' hmem).2.2
    have hr : 0 < radialRoot u x := Real.sqrt_pos.2 (hroot x hx)
    unfold radialSecond
    positivity
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx
    rw [(hasDerivAt_radialT hu.ne' (hroot x hx)).deriv]
    exact (radial_interior hu hu' (hD x hx)).2.2

private theorem second_ratio_algebra {r s c q T k : ℝ}
    (hr : r ≠ 0) (hT : T ≠ 0) (hk : k ≠ 0) (hk2 : 1-k^2 ≠ 0)
    (hq : q=r*k) (hc : c=r*(T+k)) (hs : s^2=r^2*(1-k^2)) :
    Real.pi^2*T*(c*r^2+s^2*q)/q^3 =
      radialRatio T k*(Real.pi*s*T/q)^2 := by
  rw [hq,hc]
  simp only [div_pow,mul_pow]
  rw [hs]
  unfold radialRatio
  field_simp [hr,hT,hk,hk2]
  ring

theorem radialSecond_eq_ratio {r a : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ Set.Ioo 0 (maxArc r)) :
    radialSecond r a = radialRatio (radialT r a) (radialK r a)*(radialFirst r a)^2 := by
  obtain ⟨hk0,hk1,_⟩ := radial_interior hr hr3 ha
  have hT := (radial_bounds hr hr3 ⟨ha.1.le,ha.2.le⟩).1
  have hq2 := (root_bounds hr hr3 ⟨ha.1.le,ha.2.le⟩).2.2
  have hk2 : 1-(radialK r a)^2 ≠ 0 := by
    have hp := mul_pos (sub_pos.mpr hk1) (show 0 < 1+radialK r a by linarith)
    nlinarith
  have hq : radialRoot r a=r*radialK r a := by
    unfold radialK
    field_simp [hr.ne']
  have hc : Real.cos (Real.pi*a)=r*(radialT r a+radialK r a) := by
    unfold radialT outerRadius radialK
    field_simp [hr.ne']
    ring
  have hs : (Real.sin (Real.pi*a))^2=r^2*(1-(radialK r a)^2) := by
    unfold radialK
    field_simp [hr.ne']
    nlinarith
  exact second_ratio_algebra hr.ne' hT.ne' hk0.ne' hk2 hq hc hs

/-- A real owner satisfying the two-anchor quadratic lies above the very
same lower radial root; no selected branch is postulated as an input. -/
theorem owner_above_radial {r a t : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (ha : a ∈ physicalDomain r)
    (howner : 1+t^2-2*Real.cos (Real.pi*a)*t ≤ r^2) :
    outerRadius r a ≤ t := by
  have hq0 := (root_bounds hr hr3 ha).1
  have hq2 := (root_bounds hr hr3 ha).2.2
  have hcircle := Real.cos_sq_add_sin_sq (Real.pi*a)
  by_contra hn
  have ht : t < Real.cos (Real.pi*a)-radialRoot r a := lt_of_not_ge hn
  have hp := mul_pos
    (show 0 < Real.cos (Real.pi*a)-t-radialRoot r a by linarith)
    (show 0 < Real.cos (Real.pi*a)-t+radialRoot r a by linarith)
  nlinarith

end
end DiskCovering.Energy.SupportCapacity.ThirdRadius
