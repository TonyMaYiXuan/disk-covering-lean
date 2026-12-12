module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Actual radial coordinate and its derivatives on the physical arc domain.
The square-root endpoint is included by continuity, while derivatives are
asserted only where the radicand is positive. -/
namespace DiskCovering.Energy.SupportCapacity

noncomputable section

def maxArc (r : ℝ) : ℝ := Real.arcsin r/Real.pi
def physicalDomain (r : ℝ) : Set ℝ := Set.Icc 0 (maxArc r)
def radialRoot (r a : ℝ) : ℝ := Real.sqrt (r^2-(Real.sin (Real.pi*a))^2)
def outerRadius (r a : ℝ) : ℝ := Real.cos (Real.pi*a)-radialRoot r a
def radialT (r a : ℝ) : ℝ := outerRadius r a/r
def radialK (r a : ℝ) : ℝ := radialRoot r a/r
def radialFirst (r a : ℝ) : ℝ :=
  Real.pi*Real.sin (Real.pi*a)*radialT r a/radialRoot r a
def radialSecond (r a : ℝ) : ℝ :=
  Real.pi^2*radialT r a*
    (Real.cos (Real.pi*a)*r^2+(Real.sin (Real.pi*a))^2*radialRoot r a)/(radialRoot r a)^3

theorem radius_lt_one {r : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1) : r < 1 := by
  by_contra hn
  have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (by linarith : 0 ≤ r+1)
  nlinarith

theorem angle_bounds {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ physicalDomain r) :
    0 ≤ Real.pi*a ∧ Real.pi*a ≤ Real.arcsin r ∧ Real.pi*a < Real.pi/2 := by
  have hlo : 0 ≤ Real.pi*a := mul_nonneg Real.pi_pos.le ha.1
  have hhi : Real.pi*a ≤ Real.arcsin r := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha.2
    simpa only [mul_comm] using h
  exact ⟨hlo,hhi,hhi.trans_lt (Real.arcsin_lt_pi_div_two.2 (radius_lt_one hr hbound))⟩

theorem trig_bounds {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ physicalDomain r) :
    0 ≤ Real.sin (Real.pi*a) ∧ Real.sin (Real.pi*a) ≤ r ∧
      0 < Real.cos (Real.pi*a) := by
  obtain ⟨hlo,hhi,hhalf⟩ := angle_bounds hr hbound ha
  have hr1 : r ≤ 1 := (radius_lt_one hr hbound).le
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*a)
    (Real.arcsin_le_pi_div_two r) hhi
  rw [Real.sin_arcsin (by linarith) hr1] at hs
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos]),hs,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hhalf⟩⟩

theorem root_bounds {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ physicalDomain r) :
    0 ≤ radialRoot r a ∧ radialRoot r a ≤ r ∧
      (radialRoot r a)^2 = r^2-(Real.sin (Real.pi*a))^2 := by
  obtain ⟨hs0,hsr,_⟩ := trig_bounds hr hbound ha
  have hrad : 0 ≤ r^2-(Real.sin (Real.pi*a))^2 := by nlinarith
  have hq0 : 0 ≤ radialRoot r a := Real.sqrt_nonneg _
  have hq2 : (radialRoot r a)^2 = r^2-(Real.sin (Real.pi*a))^2 := Real.sq_sqrt hrad
  exact ⟨hq0,by nlinarith [sq_nonneg (Real.sin (Real.pi*a))],hq2⟩

theorem radial_equation {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ physicalDomain r) :
    r^2*((radialT r a)^2+2*radialT r a*radialK r a) = 1-r^2 := by
  have hq2 := (root_bounds hr hbound ha).2.2
  have hc := Real.cos_sq_add_sin_sq (Real.pi*a)
  unfold radialT outerRadius radialK
  field_simp [hr.ne']
  nlinarith

theorem radial_bounds {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ physicalDomain r) :
    0 < radialT r a ∧ 0 ≤ radialK r a ∧ radialK r a ≤ 1 ∧
      4-radialK r a ≤ radialT r a ∧ 3 < radialT r a := by
  obtain ⟨hs0,hsr,hc0⟩ := trig_bounds hr hbound ha
  obtain ⟨hq0,hqr,hq2⟩ := root_bounds hr hbound ha
  have hcircle := Real.cos_sq_add_sin_sq (Real.pi*a)
  have hcq : radialRoot r a < Real.cos (Real.pi*a) := by nlinarith
  have hT : 0 < radialT r a := div_pos (sub_pos.mpr hcq) hr
  have hk0 : 0 ≤ radialK r a := div_nonneg hq0 hr.le
  have hk1 : radialK r a ≤ 1 := (div_le_one hr).2 hqr
  have hfund := radial_equation hr hbound ha
  have hM : 16 ≤ (radialT r a)^2+2*radialT r a*radialK r a := by
    by_contra hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (sq_pos_of_pos hr)
    rw [hfund] at hlt
    nlinarith
  have hTk : 4 ≤ radialT r a+radialK r a := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn))
      (show 0 < 4+(radialT r a+radialK r a) by linarith)
    nlinarith [sq_nonneg (radialK r a)]
  have hT3 : 3 < radialT r a := by
    by_contra hn
    have ht3 := le_of_not_gt hn
    have ht2 : (radialT r a)^2 ≤ 9 := by
      have hh := mul_le_mul ht3 ht3 hT.le (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith
    have htk := mul_le_mul_of_nonneg_left hk1 (show 0 ≤ 2*radialT r a by positivity)
    nlinarith
  exact ⟨hT,hk0,hk1,by linarith,hT3⟩

theorem sine_lt_radius {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a < maxArc r) : Real.sin (Real.pi*a) < r := by
  have hangle : Real.pi*a < Real.arcsin r := by
    have h := (lt_div_iff₀ Real.pi_pos).mp ha1
    simpa only [mul_comm] using h
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi*a by nlinarith [Real.pi_pos])
    (Real.arcsin_le_pi_div_two r) hangle
  simpa only [Real.sin_arcsin (by linarith : -1 ≤ r) (radius_lt_one hr hbound).le] using hs

theorem radicand_pos {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a < maxArc r) :
    0 < r^2-(Real.sin (Real.pi*a))^2 := by
  have hs0 := (trig_bounds hr hbound ⟨ha0,ha1.le⟩).1
  have hsr := sine_lt_radius hr hbound ha0 ha1
  have hp := mul_pos (sub_pos.mpr hsr) (show 0 < r+Real.sin (Real.pi*a) by linarith)
  nlinarith

theorem radial_interior {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ Set.Ioo 0 (maxArc r)) :
    0 < radialK r a ∧ radialK r a < 1 ∧ 0 < radialFirst r a := by
  have hq : 0 < radialRoot r a := Real.sqrt_pos.2 (radicand_pos hr hbound ha.1.le ha.2)
  have hb := radial_bounds hr hbound ⟨ha.1.le,ha.2.le⟩
  have haπ := (angle_bounds hr hbound ⟨ha.1.le,ha.2.le⟩).2.2
  have hs : 0 < Real.sin (Real.pi*a) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ha.1) (by linarith [Real.pi_pos])
  have hq2 := (root_bounds hr hbound ⟨ha.1.le,ha.2.le⟩).2.2
  have hqr : radialRoot r a < r := by nlinarith
  have hT0 := hb.1
  exact ⟨div_pos hq hr,(div_lt_one hr).2 hqr,by unfold radialFirst; positivity⟩

theorem continuous_radialT (r : ℝ) : Continuous (radialT r) := by
  fun_prop [radialT,outerRadius,radialRoot]

theorem hasDerivAt_radialRoot {r a : ℝ}
    (hpos : 0 < r^2-(Real.sin (Real.pi*a))^2) :
    HasDerivAt (radialRoot r)
      (-Real.pi*Real.sin (Real.pi*a)*Real.cos (Real.pi*a)/radialRoot r a) a := by
  have ha : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi a := by
    simpa using (hasDerivAt_id a).const_mul Real.pi
  have hd := ((hasDerivAt_const a (r^2)).sub (ha.sin.pow 2)).sqrt hpos.ne'
  convert hd using 1 <;> first | rfl | (dsimp [radialRoot]; ring)

theorem hasDerivAt_radialT {r a : ℝ} (hr : r ≠ 0)
    (hpos : 0 < r^2-(Real.sin (Real.pi*a))^2) :
    HasDerivAt (radialT r) (radialFirst r a) a := by
  have ha : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi a := by
    simpa using (hasDerivAt_id a).const_mul Real.pi
  have hq := hasDerivAt_radialRoot hpos
  have hqne : radialRoot r a ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  convert (ha.cos.sub hq).div_const r using 1 <;> try rfl
  unfold radialFirst radialT outerRadius
  field_simp [hr,hqne]
  ring

theorem hasDerivAt_radialFirst {r a : ℝ} (hr : r ≠ 0)
    (hpos : 0 < r^2-(Real.sin (Real.pi*a))^2) :
    HasDerivAt (radialFirst r) (radialSecond r a) a := by
  have ha : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi a := by
    simpa using (hasDerivAt_id a).const_mul Real.pi
  have hq := hasDerivAt_radialRoot hpos
  have hT := hasDerivAt_radialT hr hpos
  have hqne : radialRoot r a ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hq2 : (radialRoot r a)^2 = r^2-(Real.sin (Real.pi*a))^2 := Real.sq_sqrt hpos.le
  have hd := ((ha.sin.mul hT).const_mul Real.pi).div hq hqne
  change HasDerivAt (fun x : ℝ =>
    Real.pi*(Real.sin (Real.pi*x)*radialT r x)/radialRoot r x) _ a at hd
  have hfun : (fun x : ℝ =>
      Real.pi*(Real.sin (Real.pi*x)*radialT r x)/radialRoot r x) = radialFirst r := by
    funext x
    dsimp [radialFirst]
    ring
  rw [hfun] at hd
  apply hd.congr_deriv
  simp only [Pi.mul_apply]
  unfold radialFirst radialSecond
  field_simp [hqne]
  nlinarith [congrArg (fun q : ℝ =>
    radialT r a*Real.cos (Real.pi*a)*q) hq2]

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

theorem radialSecond_eq_ratio {r a : ℝ} (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (ha : a ∈ Set.Ioo 0 (maxArc r)) :
    radialSecond r a = radialRatio (radialT r a) (radialK r a)*(radialFirst r a)^2 := by
  obtain ⟨hk0,hk1,_⟩ := radial_interior hr hbound ha
  have hT := (radial_bounds hr hbound ⟨ha.1.le,ha.2.le⟩).1
  have hq2 := (root_bounds hr hbound ⟨ha.1.le,ha.2.le⟩).2.2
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

theorem radius_bound_of_sqrt {r : ℝ} (hr : 0 < r)
    (hbound : r ≤ 1/Real.sqrt 17) : 17*r^2 ≤ 1 := by
  have hs : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 17)^2=17 := Real.sq_sqrt (by norm_num)
  have hm : r*Real.sqrt 17 ≤ 1 := (le_div_iff₀ hs).mp hbound
  have hm0 : 0 ≤ r*Real.sqrt 17 := by positivity
  have hp := mul_le_mul hm hm hm0 (by norm_num : (0 : ℝ) ≤ 1)
  have hp' : (r*Real.sqrt 17)^2 ≤ 1 := by nlinarith
  rw [mul_pow,hs2] at hp'
  nlinarith

end
end DiskCovering.Energy.SupportCapacity
