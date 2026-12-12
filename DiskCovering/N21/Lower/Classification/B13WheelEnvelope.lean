module

public import DiskCovering.N21.Lower.Classification.CapacityCalculus
public import DiskCovering.Energy.SupportCapacity.SupportCapacityEnvelopeDerivative
public import DiskCovering.Energy.SupportCapacity.SupportCapacityEnvelope

@[expose] public section

/-! The E envelope at the actual price 1/8 on the N21 radial range.
The shared E/J theorem assumes 17 r² ≤ 1, which is false at N21's U.
This proof uses E alone, 5/2 ≤ T ≤ 4, and the explicit bound on its
logarithmic curvature.  Thus no invalid smaller-radius theorem is reused. -/

namespace DiskCovering.N21.Lower.Classification.B13WheelEnvelope

open Energy.SupportCapacity
open DiskCovering.N21.Lower.Classification.Capacity
open scoped BigOperators
noncomputable section

def eta : ℝ := 1/8
def phase (T : ℝ) : ℝ := phaseCos .E eta T
def theta (T : ℝ) : ℝ := Real.arccos (phase T)
def profile (T : ℝ) : ℝ := envelopeProfile .E eta T
def profileFirst (T : ℝ) : ℝ := pricedFirst 1 (81/64) eta T
def profileSecond (T : ℝ) : ℝ := pricedSecond 1 (81/64) eta T

theorem phase_formula (T : ℝ) : phase T=((T-1)^2+9)/(10*(T-1)) := by
  by_cases hT : T=1
  · subst T
    norm_num [phase,phaseCos,eta]
  · unfold phase phaseCos eta
    field_simp [show T-1≠0 by exact sub_ne_zero.mpr hT]
    ring

theorem phase_bounds {T : ℝ} (hlo : 2<T) (hhi : T<10) : 0<phase T ∧ phase T<1 := by
  have hR : 0<T-1 := by linarith
  have hm := mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  rw [phase_formula]
  refine ⟨div_pos (by positivity) (by positivity), ?_⟩
  apply (div_lt_one (by positivity : 0<10*(T-1))).mpr
  nlinarith

theorem theta_mem {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    theta T ∈ Set.Icc (0 : ℝ) (Real.pi/2) :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (phase_bounds hlo hhi).1.le⟩

theorem theta_cos {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    Real.cos (theta T)=phase T :=
  Real.cos_arccos (by linarith [(phase_bounds hlo hhi).1]) (phase_bounds hlo hhi).2.le

theorem price_radicand {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    0<(81/64 : ℝ)-eta^2*(T-1)^2 := by
  have h := mul_pos (sub_pos.mpr hhi) (show 0<T+8 by linarith)
  unfold eta
  nlinarith

theorem theta_differentiable {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    DifferentiableAt ℝ theta T := by
  have hR := (hasDerivAt_id T).sub_const 1
  have hc : HasDerivAt phase
      (((2*(T-1))* (10*(T-1))-((T-1)^2+9)*10)/(10*(T-1))^2) T := by
    have hh := ((hR.pow 2).add_const 9).div (hR.const_mul 10) (by linarith : 10*(T-1)≠0)
    convert hh using 1 <;> first
      | exact funext phase_formula
      | simp [Pi.pow_apply]
  have hb := phase_bounds hlo hhi
  exact ((Real.hasDerivAt_arccos (by linarith : phase T≠-1)
    (by linarith : phase T≠1)).comp T hc).differentiableAt

theorem optimizer_den {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    Eden (T-1) (theta T)=(4/5)*((T-1)^2-1) := by
  unfold Eden
  rw [theta_cos hlo hhi, phase_formula]
  field_simp [show T-1≠0 by linarith]
  ring

theorem optimizer_stationary {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    ((T-1)*Real.cos (theta T)-1)/Eden (T-1) (theta T)=eta := by
  rw [optimizer_den hlo hhi,theta_cos hlo hhi,phase_formula]
  have hN : (T-1)^2-1≠0 := by nlinarith
  unfold eta
  field_simp [show T-1≠0 by linarith, hN]
  ring

theorem envelope_factor {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    -Real.sin (theta T)/(Real.pi*Eden (T-1) (theta T))=profileFirst T := by
  let q := Energy.SupportCapacity.profileRoot 1 1 T
  let z := priceRoot 1 (81/64) eta T
  have hR : 0<T-1 := by linarith
  have hq : 0<q := Energy.SupportCapacity.profileRoot_pos (by norm_num) (by linarith)
  have hq2 : q^2=(T-1)^2-1 := by
    simpa [q, Energy.SupportCapacity.profileRoot] using
      Real.sq_sqrt (by nlinarith : 0≤(T-1)^2-1)
  have hz : 0<z := Real.sqrt_pos.mpr (price_radicand hlo hhi)
  have hz2 : z^2=(81/64 : ℝ)-eta^2*(T-1)^2 := Real.sq_sqrt (price_radicand hlo hhi).le
  have hs : 0≤Real.sin (theta T) := by
    rw [theta, Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hc := Real.sin_sq_add_cos_sq (theta T)
  rw [theta_cos hlo hhi] at hc
  have hid : (1-(phase T)^2)*((T-1)*(5/4))^2 =
      ((T-1)^2-1)*((81/64 : ℝ)-eta^2*(T-1)^2) := by
    rw [phase_formula]
    unfold eta
    field_simp [hR.ne']
    ring
  have hprod : Real.sin (theta T)*((T-1)*(5/4))=q*z := by
    apply nonneg_eq_of_sq_eq (by positivity) (by positivity)
    calc
      _ = (1 - phase T ^ 2) * ((T-1)*(5/4)) ^ 2 := by
        rw [mul_pow, show Real.sin (theta T)^2 = 1 - phase T^2 by linarith]
      _ = _ := by rw [hid, mul_pow, hq2, hz2]
  have hsin : Real.sin (theta T)=q*z/((T-1)*(5/4)) :=
    (eq_div_iff (by positivity : (T-1)*(5/4)≠0)).mpr hprod
  rw [hsin, optimizer_den hlo hhi, ← hq2]
  unfold profileFirst pricedFirst Energy.SupportCapacity.profileFirst
  change -(q*z/((T-1)*(5/4)))/(Real.pi*((4/5)*q^2)) =
    z*(-1/(Real.pi*(T-1)*q))
  field_simp [hR.ne', hq.ne', Real.pi_ne_zero]

theorem profile_formula (T : ℝ) :
    profile T=Ecore (T-1) (theta T)-eta*theta T/Real.pi := by
  rw [profile, envelopeProfile_E]
  rfl

theorem hasDerivAt_profile {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    HasDerivAt profile (profileFirst T) T := by
  have hb := (theta_differentiable hlo hhi).hasDerivAt
  have hD := Eden_pos (show 1<T-1 by linarith) (b := theta T)
  have hs := (div_eq_iff hD.ne').mp (optimizer_stationary hlo hhi)
  have h := (hasDerivAt_Ecore_comp ((hasDerivAt_id T).sub_const 1) hb
    (by simpa using (show 1<T-1 by linarith))).sub ((hb.const_mul eta).div_const Real.pi)
  have hfun : profile = (fun t => Ecore (id t - 1) (theta t)) -
      (fun x => eta * theta x / Real.pi) := funext profile_formula
  have hderiv :
      (((id T - 1) * Real.cos (theta T) - 1) * deriv theta T -
        Real.sin (theta T) * 1) / (Real.pi * Eden (id T - 1) (theta T)) -
        eta * deriv theta T / Real.pi = profileFirst T := by
    simp only [id_eq, hs, ← envelope_factor hlo hhi]
    field_simp [Real.pi_ne_zero, hD.ne']; ring
  rw [hfun]
  rwa [hderiv] at h

theorem hasDerivAt_profileFirst {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    HasDerivAt profileFirst (profileSecond T) T :=
  hasDerivAt_pricedFirst (by linarith) (price_radicand hlo hhi)

theorem profileFirst_negative {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    profileFirst T<0 := pricedFirst_neg (by linarith) (price_radicand hlo hhi)

/-- The numerator after translating y by 3/2 has only positive coefficients. -/
theorem comparison_bound {y : ℝ} (hy : 3/2≤y) : comparisonB y≤15/8 := by
  have hy0 : 0<y := by linarith
  have hden : 0<y*(y^2-1) := mul_pos hy0 (by nlinarith)
  have hid : (15/8 : ℝ)*(y*(y^2-1))-(2*y^2-1) =
      (15/8)*(y-3/2)^3+(103/16)*(y-3/2)^2+(153/32)*(y-3/2)+1/64 := by ring
  have hp : 0≤(15/8 : ℝ)*(y-3/2)^3+(103/16)*(y-3/2)^2+(153/32)*(y-3/2)+1/64 := by
    have : 0≤y-3/2 := by linarith
    positivity
  unfold comparisonB
  apply (div_le_iff₀ hden).mpr
  linarith

theorem price_ratio_bound {T : ℝ} (hlo : 5/2≤T) (hhi : T≤4) :
    pricedRatio 1 (81/64) eta T≤2 := by
  have hR0 : 0≤T-1 := by linarith
  have hR3 : T-1≤3 := by linarith
  have hR2 : (T-1)^2≤9 := by nlinarith
  have hden : 0<81-(T-1)^2 := by linarith
  have hx : (T-1)/(81-(T-1)^2)≤1/24 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hb := comparison_bound (show 3/2≤T-1 by linarith)
  have he : (T-1)*eta^2/((81/64 : ℝ)-eta^2*(T-1)^2)=
      (T-1)/(81-(T-1)^2) := by
    rw [show eta^2 = (1 : ℝ)/64 by norm_num [eta]]
    rw [show (81/64 : ℝ) - (1/64)*(T-1)^2 = (81-(T-1)^2)/64 by ring]
    rw [div_div_eq_mul_div]
    ring
  unfold pricedRatio
  rw [he]
  linarith

theorem profileSecond_bound {T : ℝ} (hlo : 5/2≤T) (hhi : T≤4) :
    profileSecond T≤-2*profileFirst T := by
  have hf := profileFirst_negative (by linarith : 2<T) (by linarith : T<10)
  have h := mul_le_mul_of_nonneg_left (price_ratio_bound hlo hhi) (neg_nonneg.mpr hf.le)
  change -profileFirst T*pricedRatio 1 (81/64) eta T≤-2*profileFirst T
  nlinarith

/-! Actual maxima in the complete normalized chord-angle interval. -/
theorem angular_deriv {T : ℝ} (hT : 2<T) (u : ℝ) :
    HasDerivAt (angularCapacity .E T) (angularFirst .E T u) u := by
  have hb : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have h := hasDerivAt_Ecore_comp (hasDerivAt_const u (T-1)) hb (by linarith)
  convert h using 1 <;> try rfl
  unfold angularFirst
  field_simp [Real.pi_ne_zero,(Eden_pos (show 1<T-1 by linarith) (b := Real.pi*u)).ne']
  ring

theorem angular_second_deriv {T : ℝ} (hT : 2<T) (u : ℝ) :
    HasDerivAt (angularFirst .E T) (angularSecond .E T u) u := by
  have hb : HasDerivAt (fun x : ℝ => Real.pi*x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have hn := (hb.cos.const_mul (T-1)).sub_const 1
  have hd : HasDerivAt (fun x => Eden (T-1) (Real.pi*x))
      (2*Real.pi*(T-1)*Real.sin (Real.pi*u)) u := by
    convert ((hasDerivAt_const u ((T-1)^2)).sub
      (hb.cos.const_mul (2*(T-1)))).add_const 1 using 1 <;>
      first | rfl | ring
  have hD := Eden_pos (show 1<T-1 by linarith) (b := Real.pi*u)
  convert hn.div hd hD.ne' using 1 <;> try rfl
  unfold angularSecond Eden
  field_simp [hD.ne']
  ring

theorem angular_concave {T : ℝ} (hT : 2<T) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1/2)) (angularCapacity .E T) := by
  have hc : Continuous (angularCapacity .E T) :=
    continuous_iff_continuousAt.mpr (fun u => (angular_deriv hT u).continuousAt)
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hc.continuousOn
    (fun u _ => (angular_deriv hT u).hasDerivWithinAt)
    (fun u _ => (angular_second_deriv hT u).hasDerivWithinAt)
  intro u hu
  have hu' : 0<u ∧ u<1/2 := by simpa only [interior_Icc,Set.mem_Ioo] using hu
  have hs : 0≤Real.sin (Real.pi*u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hR : 0<(T-1)^2-1 := by nlinarith
  have hR0 : 0<T-1 := by linarith
  unfold angularSecond
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem angular_le_profile {T u : ℝ} (hlo : 2<T) (hhi : T<10)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) : angularCapacity .E T u-eta*u≤profile T := by
  let u₀ := theta T/Real.pi
  have ht := theta_mem hlo hhi
  have hu₀ : u₀∈Set.Icc (0 : ℝ) (1/2) :=
    ⟨div_nonneg ht.1 Real.pi_pos.le, (div_le_iff₀ Real.pi_pos).mpr (by linarith [ht.2])⟩
  have hmul : Real.pi*u₀=theta T := by dsimp [u₀]; field_simp [Real.pi_ne_zero]
  have hs : angularFirst .E T u₀=eta := by
    change ((T-1)*Real.cos (Real.pi*u₀)-1)/Eden (T-1) (Real.pi*u₀)=eta
    rw [hmul]
    exact optimizer_stationary hlo hhi
  have hc := angular_concave hlo
  have hd := angular_deriv hlo u₀
  rw [hs] at hd
  have hvalue : angularCapacity .E T u₀-eta*u₀=profile T := by
    rw [profile_formula]
    change Ecore (T-1) (Real.pi*u₀) - eta*u₀ = _
    rw [hmul]
    dsimp [u₀]
    ring
  rw [← hvalue]
  by_cases hr : u₀<u
  · have h := hc.slope_le_of_hasDerivAt hu₀ hu hr hd
    rw [slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hr)).mp h
    nlinarith
  · by_cases hl : u<u₀
    · have h := hc.le_slope_of_hasDerivAt hu hu₀ hl hd
      rw [slope_def_field] at h
      have h' := (le_div_iff₀ (sub_pos.mpr hl)).mp h
      nlinarith
    · have he : u=u₀ := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      rw [he]

/-- Positive-denominator arctangent, expressed by the angle of its unit
vector.  The sign of the sine is part of the proof. -/
theorem arctan_as_arccos {d s : ℝ} (hd : 0<d) (hs : 0≤s) :
    Real.arctan (s/d)=Real.arccos (d/Real.sqrt (d^2+s^2)) := by
  have hQ : 0<d^2+s^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg s)
  have hroot : Real.sqrt (1+(s/d)^2)=Real.sqrt (d^2+s^2)/d := by
    apply nonneg_eq_of_sq_eq (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hd.le)
    rw [Real.sq_sqrt (by positivity : 0≤1+(s/d)^2)]
    simp only [div_pow, Real.sq_sqrt hQ.le]
    field_simp [hd.ne']
  have hcos : Real.cos (Real.arctan (s/d))=d/Real.sqrt (d^2+s^2) := by
    rw [Real.cos_arctan, hroot]
    field_simp [hd.ne',(Real.sqrt_pos.mpr hQ).ne']
  have htheta0 : 0≤Real.arctan (s/d) := by
    have h := Real.arctan_mono (div_nonneg hs hd.le)
    simpa only [Real.arctan_zero] using h
  have hthetaPi : Real.arctan (s/d)≤Real.pi :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  calc
    Real.arctan (s/d) = Real.arccos (Real.cos (Real.arctan (s/d))) :=
      (Real.arccos_cos htheta0 hthetaPi).symm
    _ = _ := by rw [hcos]

/-- This is the closed value used by the independent rational endpoint
checker, proved equal to the attained E-price maximum. -/
theorem profile_closed {T : ℝ} (hlo : 2<T) (hhi : T<10) :
    profile T =
      Real.arccos ((T-1-phase T)/Real.sqrt ((T-1)^2-2*(T-1)*phase T+1))/Real.pi -
        (1/8 : ℝ)*Real.arccos (phase T)/Real.pi := by
  have hc := theta_cos hlo hhi
  have hs : 0≤Real.sin (theta T) := by
    rw [theta, Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hd : 0<T-1-Real.cos (theta T) := by
    linarith [Real.cos_le_one (theta T)]
  have h := arctan_as_arccos hd hs
  have hrad : (T-1-Real.cos (theta T))^2+Real.sin (theta T)^2 =
      (T-1)^2-2*(T-1)*phase T+1 := by
    rw [← hc]
    nlinarith [Real.sin_sq_add_cos_sq (theta T)]
  rw [profile_formula]
  unfold Ecore
  rw [h, hrad, hc]
  rfl

/-! Composition with the actual N21 owner radial function. -/
def envelope (a : ℝ) : ℝ := profile (ownerDistance a)
def envelopeFirst (a : ℝ) : ℝ :=
  profileFirst (ownerDistance a)*Energy.SupportCapacity.RadialCalculus.radialFirst U a
def envelopeSecond (a : ℝ) : ℝ :=
  profileSecond (ownerDistance a)*Energy.SupportCapacity.RadialCalculus.radialFirst U a^2+
    profileFirst (ownerDistance a)*Energy.SupportCapacity.RadialCalculus.radialSecond U a

theorem radial_range {a : ℝ} (ha : a∈Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) :
    5/2≤ownerDistance a ∧ ownerDistance a≤4 := by
  refine ⟨Energy.SupportCapacity.CapacityCalculus.closed_radial_lower (by norm_num [U]) (by norm_num [U]) ha, ?_⟩
  have hc := Real.cos_le_one (Real.pi*a)
  have hq := Real.sqrt_nonneg (U^2-Real.sin (Real.pi*a)^2)
  unfold ownerDistance
  apply (div_le_iff₀ (by norm_num [U] : 0<U)).mpr
  have hu4 : 1 ≤ 4*U := by norm_num [U]
  linarith only [hc, hq, hu4]

theorem envelope_deriv {a : ℝ}
    (ha : a∈interior (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi))) :
    HasDerivAt envelope (envelopeFirst a) a := by
  have hb := radial_range (interior_subset ha)
  obtain ⟨_,_,hq⟩ := Energy.SupportCapacity.RadialCalculus.interior_bounds (by norm_num [U]) (by norm_num [U]) ha
  exact (hasDerivAt_profile (T := ownerDistance a)
    (by linarith [hb.1]) (by linarith [hb.2])).comp a
    (Energy.SupportCapacity.RadialCalculus.hasDerivAt_radial (by norm_num [U]) hq)

theorem envelope_first_deriv {a : ℝ}
    (ha : a∈interior (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi))) :
    HasDerivAt envelopeFirst (envelopeSecond a) a := by
  have hb := radial_range (interior_subset ha)
  obtain ⟨_,_,hq⟩ := Energy.SupportCapacity.RadialCalculus.interior_bounds (by norm_num [U]) (by norm_num [U]) ha
  have hp := (hasDerivAt_profileFirst (T := ownerDistance a)
    (by linarith [hb.1]) (by linarith [hb.2])).comp a
    (Energy.SupportCapacity.RadialCalculus.hasDerivAt_radial (by norm_num [U]) hq)
  have h := hp.mul (Energy.SupportCapacity.RadialCalculus.hasDerivAt_radialFirst (by norm_num [U]) hq)
  convert h using 1 <;> try rfl
  simp only [envelopeSecond, Function.comp_apply,
    show ownerDistance a = Energy.SupportCapacity.RadialCalculus.radial U a from rfl]
  ring

theorem envelope_second_nonpositive {a : ℝ}
    (ha : a∈interior (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi))) :
    envelopeSecond a≤0 := by
  have hb := radial_range (interior_subset ha)
  have hf := profileFirst_negative (by linarith [hb.1]) (by linarith [hb.2])
  have ho := profileSecond_bound hb.1 hb.2
  have hi := Energy.SupportCapacity.RadialCalculus.radialSecond_gt_twice_square (by norm_num [U]) (by norm_num [U]) ha
  have hm₀ := mul_le_mul_of_nonneg_right ho (sq_nonneg (Energy.SupportCapacity.RadialCalculus.radialFirst U a))
  have hm₁ := mul_le_mul_of_nonpos_left hi.le hf.le
  unfold envelopeSecond
  nlinarith

theorem envelope_continuous :
    ContinuousOn envelope (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) := by
  intro a ha
  have hb := radial_range ha
  change 5/2 ≤ Energy.SupportCapacity.RadialCalculus.radial U a ∧ Energy.SupportCapacity.RadialCalculus.radial U a ≤ 4 at hb
  exact ((hasDerivAt_profile (by linarith [hb.1]) (by linarith [hb.2])).continuousAt.comp
    (Energy.SupportCapacity.RadialCalculus.continuous_radial U).continuousAt).continuousWithinAt

theorem envelope_concave :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) envelope := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) envelope_continuous
    (fun a ha => (envelope_deriv ha).hasDerivWithinAt)
    (fun a ha => (envelope_first_deriv ha).hasDerivWithinAt)
  exact fun a ha => envelope_second_nonpositive ha

theorem envelope_first_nonpositive {a : ℝ}
    (ha : a∈interior (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi))) :
    envelopeFirst a≤0 := by
  have hb := radial_range (interior_subset ha)
  have hs := (Energy.SupportCapacity.RadialCalculus.interior_bounds (by norm_num [U]) (by norm_num [U]) ha).1
  have ht : 0≤ownerDistance a := by linarith [hb.1]
  have hr : 0≤Energy.SupportCapacity.RadialCalculus.radialFirst U a := by
    change 0≤Real.pi*Real.sin (Real.pi*a)*ownerDistance a/
      Real.sqrt (U^2-Real.sin (Real.pi*a)^2)
    positivity
  exact mul_nonpos_of_nonpos_of_nonneg
    (profileFirst_negative (by linarith [hb.1]) (by linarith [hb.2])).le hr

theorem envelope_antitone :
    AntitoneOn envelope (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) envelope_continuous
    (fun a ha => (envelope_deriv ha).hasDerivWithinAt)
  exact fun a ha => envelope_first_nonpositive ha

theorem envelope_le_zero {a : ℝ}
    (ha : a∈Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) : envelope a≤envelope 0 := by
  have h0 : (0 : ℝ)∈Set.Icc 0 (Real.arcsin U/Real.pi) :=
    ⟨le_rfl, ha.1.trans ha.2⟩
  exact envelope_antitone h0 ha ha.1

theorem envelope_tangent {a₀ a : ℝ}
    (h₀ : a₀∈interior (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)))
    (ha : a∈Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) :
    envelope a≤envelope a₀+envelopeFirst a₀*(a-a₀) := by
  have hc := envelope_concave
  have hd := envelope_deriv h₀
  by_cases hr : a₀<a
  · have h := hc.slope_le_of_hasDerivAt (interior_subset h₀) ha hr hd
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hr)).mp h
    linarith
  · by_cases hl : a<a₀
    · have h := hc.le_slope_of_hasDerivAt ha (interior_subset h₀) hl hd
      rw [slope_def_field] at h
      have hh := (le_div_iff₀ (sub_pos.mpr hl)).mp h
      nlinarith
    · have he : a=a₀ := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp [he]

theorem E_le_envelope {a u : ℝ}
    (ha : a∈Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi))
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Energy.SupportCapacity.E U a u≤envelope a+eta*u := by
  have hb := radial_range ha
  have h := angular_le_profile (T := ownerDistance a) (by linarith [hb.1])
    (by linarith [hb.2]) hu
  change angularCapacity .E (ownerDistance a) u≤profile (ownerDistance a)+eta*u
  linarith

theorem envelope_closed {a : ℝ}
    (ha : a∈Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) :
    envelope a =
      Real.arccos ((ownerDistance a-1-phase (ownerDistance a))/
        Real.sqrt ((ownerDistance a-1)^2-2*(ownerDistance a-1)*phase (ownerDistance a)+1))/Real.pi -
      (1/8 : ℝ)*Real.arccos (phase (ownerDistance a))/Real.pi := by
  have h := radial_range ha
  exact profile_closed (by linarith [h.1]) (by linarith [h.2])

end
end DiskCovering.N21.Lower.Classification.B13WheelEnvelope
