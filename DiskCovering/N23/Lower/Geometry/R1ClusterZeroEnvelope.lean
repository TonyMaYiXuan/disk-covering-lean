module

public import DiskCovering.N23.Lower.Geometry.R1ClusterRadialProfile

@[expose] public section

/-! Exact zero-price normal profile and uniform derivative bounds on
the short arc interval forced by a three-fan cluster. These bounds are
proved for the entire interval, without numerical derivative inputs.
-/
namespace DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
open Root (U upperRadiusQ)

open Energy.SupportCapacity
noncomputable section

def F0 (a : ℝ) : ℝ := pricedEnvelope .E U 0 a

/-- The zero-price optimizer is the actual maximum. Its value reduces
to the elementary circle profile, with both inverse-trigonometric
branches justified on their principal intervals. -/
theorem zero_envelopeProfile_eq {T : ℝ} (hT : 3<T) :
    envelopeProfile .E 0 T=profile 1 1 T := by
  have hz : 0<T-1 := by linarith
  have hz1 : 1<T-1 := by linarith
  have hp : 0<profileRoot 1 1 T := profileRoot_pos (by norm_num) hz1
  have hp2 : (profileRoot 1 1 T)^2=(T-1)^2-1 := by
    simpa only [profileRoot,one_pow] using Real.sq_sqrt
      (show 0≤(T-1)^2-1 by nlinarith)
  have hc : Real.cos (optimizerAngle .E 0 T)=1/(T-1) := by
    have h := optimizer_cos .E hT (by norm_num : (0 : ℝ)≤0) (by simp)
    simpa only [phaseCos,zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul] using h
  have hs : Real.sin (optimizerAngle .E 0 T)=profileRoot 1 1 T/(T-1) := by
    simp only [optimizerAngle,phaseCos,zero_mul,mul_zero,zero_add,add_zero,
      mul_one,Real.sin_arccos]
    exact arcsin_root_normalize (j:=1) (c:=1) (T:=T) (by norm_num) hz1
  have hden : T-1-1/(T-1)=(profileRoot 1 1 T)^2/(T-1) := by
    apply (eq_div_iff hz.ne').mpr
    field_simp [hz.ne']
    nlinarith only [hp2]
  have hquot : Real.sin (optimizerAngle .E 0 T)/
      (T-1-Real.cos (optimizerAngle .E 0 T))=1/profileRoot 1 1 T := by
    rw [hs,hc,hden]
    field_simp [hz.ne',hp.ne']
  have hx0 : 0<1/(T-1) := one_div_pos.mpr hz
  have hx1 : 1/(T-1)<1 := (div_lt_one hz).mpr hz1
  have hb0 : 0≤Real.arcsin (1/(T-1)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx0.le
  have hb1 : Real.arcsin (1/(T-1))<Real.pi/2 :=
    Real.arcsin_lt_pi_div_two.mpr hx1
  have hbc : Real.cos (Real.arcsin (1/(T-1)))=profileRoot 1 1 T/(T-1) := by
    rw [Real.cos_arcsin]
    exact arcsin_root_normalize (j:=1) (c:=1) (T:=T) (by norm_num) hz1
  have hbs : Real.sin (Real.arcsin (1/(T-1)))=1/(T-1) :=
    Real.sin_arcsin (by linarith) hx1.le
  have htan : Real.tan (Real.arcsin (1/(T-1)))=1/profileRoot 1 1 T := by
    rw [Real.tan_eq_sin_div_cos,hbs,hbc]
    field_simp [hz.ne',hp.ne']
  rw [envelopeProfile_E]
  simp only [zero_mul,zero_div,sub_zero]
  unfold Ecore profile
  rw [hquot,←htan,Real.arctan_tan (by linarith [Real.pi_pos]) hb1]

theorem F0_eq_profile {a : ℝ} (ha : a∈physicalDomain U) :
    F0 a=Real.arcsin (1/(radialT U a-1))/Real.pi := by
  exact zero_envelopeProfile_eq (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1

theorem F0_lower {a : ℝ} (ha : a∈physicalDomain U) : 1/10≤F0 a := by
  have hT := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hz : 0<radialT U a-1 := by linarith [hT.2.2.1]
  have hx0 : 0≤1/(radialT U a-1) := (one_div_pos.mpr hz).le
  have hx1 : 1/(radialT U a-1)≤1 := (div_le_one hz).mpr (by linarith [hT.2.2.1])
  have hxlo : (1/3 : ℝ)≤1/(radialT U a-1) := by
    apply (le_div_iff₀ hz).mpr
    linarith [hT.2.1]
  have hb0 : 0≤Real.arcsin (1/(radialT U a-1)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx0
  have hsin : Real.sin (Real.arcsin (1 / (radialT U a - 1))) ≤ Real.arcsin (1 / (radialT U a - 1)) :=
    (le_abs_self _).trans ((Real.abs_sin_le_abs : |Real.sin _| ≤ |_|).trans_eq (abs_of_nonneg hb0))
  rw [Real.sin_arcsin (by linarith) hx1] at hsin
  rw [F0_eq_profile ha]
  apply (le_div_iff₀ Real.pi_pos).mpr
  have hpi : Real.pi<10/3 := by linarith [Real.pi_lt_d20]
  linarith only [hxlo,hsin,hpi]

theorem F0_first_formula {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    -envelopeFirst .E U 0 a=
      Real.sin (Real.pi*a)*radialT U a/
        (radialRoot U a*(radialT U a-1)*profileRoot 1 1 (radialT U a)) := by
  have ht := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have hz : 0<radialT U a-1 := by linarith
  have hp : 0<profileRoot 1 1 (radialT U a) :=
    profileRoot_pos (by norm_num) (by linarith)
  have hq : 0<radialRoot U a := Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  unfold envelopeFirst pricedFirst priceRoot profileFirst radialFirst
  simp only [Energy.SupportCapacity.PricedKind.shift,priceFactor,Nat.cast_one,add_zero,one_pow]
  field_simp [Real.pi_ne_zero,hz.ne',hp.ne',hq.ne']
  simp

theorem F0_first_nonpos {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    envelopeFirst .E U 0 a≤0 := by
  have hphysical : a∈physicalDomain U := ⟨ha.1,ha.2.le⟩
  have hs := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_trig hphysical).1
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hphysical).2.2.1
  have hp : 0<profileRoot 1 1 (radialT U a) :=
    profileRoot_pos (by norm_num) (by linarith)
  have hq : 0≤radialRoot U a := Real.sqrt_nonneg _
  have h := div_nonneg
    (mul_nonneg hs (show 0≤radialT U a by linarith))
    (mul_nonneg (mul_nonneg hq (show 0≤radialT U a-1 by linarith)) hp.le)
  rw [←F0_first_formula ha] at h
  linarith only [h]

/-- The derivative is with respect to the original arc a. The later
cluster derivative includes the additional factor 1/2 from arc(delta).
-/
theorem F0_first_lower {a : ℝ}
    (ha : a∈Set.Icc (0 : ℝ) (11/200)) (hphysical : a∈Set.Ico 0 (maxArc U)) :
    -envelopeFirst .E U 0 a≤3/2 := by
  let s := Real.sin (Real.pi*a)
  let q := radialRoot U a
  let T := radialT U a
  let p := profileRoot 1 1 T
  have hs := small_arc_sine ha
  have hroot := DiskCovering.N23.Lower.Geometry.EarCurvature.root_bounds ⟨hphysical.1,hphysical.2.le⟩
  have hT := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨hphysical.1,hphysical.2.le⟩
  have hq0 : 0≤q := hroot.1
  have hq2 : q^2=U^2-s^2 := hroot.2.2
  have hU : (49/800 : ℝ)<U^2 := by norm_num [U,upperRadiusQ]
  have hqlo : (7/40 : ℝ)≤q := by
    nlinarith only [hs.1,hs.2,hq0,hq2,hU]
  have hqpos : 0<q := by linarith only [hqlo]
  have hz : 0<T-1 := by dsimp [T];linarith only [hT.2.2.1]
  have hp0 : 0<p := profileRoot_pos (by norm_num) (by
    dsimp [T];linarith only [hT.2.2.1])
  have hp2 : p^2=(T-1)^2-1 := by
    have hpArg : 0≤(T-1)^2-1 := by
      have ht : 3<T := hT.2.2.1
      nlinarith only [ht]
    dsimp only [p,profileRoot]
    norm_num only [one_pow]
    exact Real.sq_sqrt hpArg
  have hplo : (4/3 : ℝ)≤p := by
    have ht : 3<T := hT.2.2.1
    nlinarith only [ht,hp0,hp2]
  have hzlo : (2 : ℝ)≤T-1 := by have ht:=hT.2.2.1;change 3<T at ht;linarith
  have hT0 : 0≤T := by linarith only [hzlo]
  have hT4 : T≤4 := by exact (hT.2.1.le).trans (by norm_num)
  have hsle : s≤q := by linarith only [hs.2,hqlo]
  have hn1 := mul_le_mul_of_nonneg_right hsle hT0
  have hn2 := mul_le_mul_of_nonneg_left hT4 hq0
  have hden : (8/3 : ℝ)≤(T-1)*p := by
    have h := mul_le_mul hzlo hplo (by norm_num : (0 : ℝ)≤4/3) hz.le
    norm_num only at h
    exact h
  have hd := mul_le_mul_of_nonneg_left hden hq0
  rw [F0_first_formula hphysical]
  change s*T/(q*(T-1)*p)≤3/2
  apply (div_le_iff₀ (mul_pos (mul_pos hqpos hz) hp0)).mpr
  nlinarith only [hn1,hn2,hd]

theorem F0_second_nonpos {a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U)) :
    envelopeSecond .E U 0 a≤0 :=
  (DiskCovering.N23.Lower.Geometry.EarCurvature.envelopeSecond_neg .E ha (by norm_num)).le

end
end DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
