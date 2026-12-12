module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityEnvelopeDerivative

@[expose] public section

/-! The E-only angular maximum for every genuine radial parameter R>1.
The shared E/J theorem assumes T>3 so that both kinds can share a domain;
that combined theorem does not apply to the repeated-normal parameter
T/2+1.  This module proves the E branch directly, with its actual weaker
domain, and then substitutes R=T/2 and the phase price 2η. -/

namespace DiskCovering.N23.Lower.Geometry.NNEnvelope
open Energy.SupportCapacity
noncomputable section

def angular (R u : ℝ) : ℝ := Ecore R (Real.pi*u)
def angularFirst (R u : ℝ) : ℝ :=
  (R*Real.cos (Real.pi*u)-1)/Eden R (Real.pi*u)
def angularSecond (R u : ℝ) : ℝ :=
  -(Real.pi*R*(R^2-1)*Real.sin (Real.pi*u))/(Eden R (Real.pi*u))^2

def phaseCos (lam R : ℝ) : ℝ := (lam*(R^2+1)+1)/(R*(1+2*lam))
def optimizerAngle (lam R : ℝ) : ℝ := Real.arccos (phaseCos lam R)
def optimizer (lam R : ℝ) : ℝ := optimizerAngle lam R/Real.pi
def envelope (lam R : ℝ) : ℝ :=
  angular R (optimizer lam R)-lam*optimizer lam R
def first (lam R : ℝ) : ℝ := pricedFirst 0 ((1+lam)^2) lam R
def second (lam R : ℝ) : ℝ := pricedSecond 0 ((1+lam)^2) lam R

theorem hasDerivAt_angular {R : ℝ} (hR : 1<R) (u : ℝ) :
    HasDerivAt (angular R) (angularFirst R u) u := by
  have hb : HasDerivAt (fun x : ℝ=>Real.pi*x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have h:=hasDerivAt_Ecore_comp (hasDerivAt_const u R) hb hR
  convert h using 1 <;> try rfl
  unfold angularFirst
  field_simp [Real.pi_ne_zero,(Eden_pos hR (b:=Real.pi*u)).ne']
  ring

theorem hasDerivAt_angularFirst {R : ℝ} (hR : 1<R) (u : ℝ) :
    HasDerivAt (angularFirst R) (angularSecond R u) u := by
  have hb : HasDerivAt (fun x : ℝ=>Real.pi*x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have hn:=(hb.cos.const_mul R).sub_const 1
  have hd : HasDerivAt (fun x=>Eden R (Real.pi*x))
      (2*Real.pi*R*Real.sin (Real.pi*u)) u := by
    convert ((hasDerivAt_const u (R^2)).sub
      (hb.cos.const_mul (2*R))).add_const 1 using 1 <;>
      first | rfl | ring
  have hD:=Eden_pos hR (b:=Real.pi*u)
  convert hn.div hd hD.ne' using 1 <;> try rfl
  unfold angularSecond Eden
  field_simp [hD.ne']
  ring

theorem angular_concaveOn {R : ℝ} (hR : 1<R) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1/2)) (angular R) := by
  have hc : Continuous (angular R) :=
    continuous_iff_continuousAt.mpr (fun u=>(hasDerivAt_angular hR u).continuousAt)
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hc.continuousOn
    (fun u _=>(hasDerivAt_angular hR u).hasDerivWithinAt)
    (fun u _=>(hasDerivAt_angularFirst hR u).hasDerivWithinAt)
  intro u hu
  have hu' : 0<u ∧ u<1/2 := by simpa only [interior_Icc,Set.mem_Ioo] using hu
  have hs : 0≤Real.sin (Real.pi*u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hR0 : 0<R := by linarith
  have hR2 : 0<R^2-1 := by nlinarith
  unfold angularSecond
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem angular_le_tangent {R u₀ u : ℝ} (hR : 1<R)
    (hu₀ : u₀∈Set.Icc (0 : ℝ) (1/2)) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    angular R u≤angular R u₀+angularFirst R u₀*(u-u₀) := by
  have hc:=angular_concaveOn hR
  have hd:=hasDerivAt_angular hR u₀
  by_cases hr : u₀<u
  · have hs:=hc.slope_le_of_hasDerivAt hu₀ hu hr hd
    rw [slope_def_field] at hs
    have hm:=(div_le_iff₀ (sub_pos.mpr hr)).mp hs
    linarith
  · by_cases hl : u<u₀
    · have hs:=hc.le_slope_of_hasDerivAt hu hu₀ hl hd
      rw [slope_def_field] at hs
      have hm:=(le_div_iff₀ (sub_pos.mpr hl)).mp hs
      nlinarith
    · have he : u=u₀:=le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp [he]

theorem phaseCos_bounds {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) : 0≤phaseCos lam R ∧ phaseCos lam R≤1 := by
  have hR0 : 0<R := by linarith
  have hden : 0<R*(1+2*lam) := by positivity
  have hm:=mul_nonpos_of_nonneg_of_nonpos (show 0≤R-1 by linarith)
    (show lam*(R-1)-1≤0 by linarith)
  constructor
  · unfold phaseCos;positivity
  · unfold phaseCos
    apply (div_le_one hden).2
    nlinarith only [hm]

theorem phaseCos_lt_one {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)<1) : phaseCos lam R<1 := by
  have hR0 : 0<R := by linarith
  have hden : 0<R*(1+2*lam) := by positivity
  have hm:=mul_neg_of_pos_of_neg (sub_pos.mpr hR)
    (show lam*(R-1)-1<0 by linarith)
  unfold phaseCos
  apply (div_lt_one hden).2
  nlinarith only [hm]

theorem optimizer_angle_mul (lam R : ℝ) :
    Real.pi*optimizer lam R=optimizerAngle lam R := by
  unfold optimizer
  field_simp [Real.pi_ne_zero]

theorem optimizer_cos {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) : Real.cos (optimizerAngle lam R)=phaseCos lam R := by
  have h:=phaseCos_bounds hR hlam hp
  exact Real.cos_arccos (by linarith [h.1]) h.2

theorem optimizer_sin_nonneg (lam R : ℝ) : 0≤Real.sin (optimizerAngle lam R) := by
  rw [optimizerAngle,Real.sin_arccos]
  exact Real.sqrt_nonneg _

theorem optimizer_mem {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) : optimizer lam R∈Set.Icc (0 : ℝ) (1/2) := by
  have h0:=Real.arccos_nonneg (phaseCos lam R)
  have h1:=Real.arccos_le_pi_div_two.2 (phaseCos_bounds hR hlam hp).1
  constructor
  · exact div_nonneg h0 Real.pi_pos.le
  · apply (div_le_iff₀ Real.pi_pos).2
    change Real.arccos (phaseCos lam R)≤(1/2 : ℝ)*Real.pi
    linarith

theorem optimizer_den {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) :
    Eden R (optimizerAngle lam R)=(R^2-1)/(1+2*lam) := by
  unfold Eden
  rw [optimizer_cos hR hlam hp]
  unfold phaseCos
  field_simp [show R≠0 by linarith,show 1+2*lam≠0 by positivity]
  ring

theorem optimizer_sine_identity {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) :
    Real.sin (optimizerAngle lam R)^2*(R*(1+2*lam))^2=
      (R^2-1)*((1+lam)^2-lam^2*R^2) := by
  have hc:=Real.sin_sq_add_cos_sq (optimizerAngle lam R)
  rw [optimizer_cos hR hlam hp] at hc
  have hid : (1-phaseCos lam R^2)*(R*(1+2*lam))^2=
      (R^2-1)*((1+lam)^2-lam^2*R^2) := by
    unfold phaseCos
    field_simp [show R≠0 by linarith,show 1+2*lam≠0 by positivity]
    ring
  rw [show Real.sin (optimizerAngle lam R)^2=1-phaseCos lam R^2 by linarith]
  exact hid

theorem optimizer_stationary {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) : angularFirst R (optimizer lam R)=lam := by
  unfold angularFirst
  rw [optimizer_angle_mul]
  apply (div_eq_iff (Eden_pos hR).ne').2
  unfold Eden
  rw [optimizer_cos hR hlam hp]
  unfold phaseCos
  field_simp [show R≠0 by linarith,show 1+2*lam≠0 by positivity]
  ring

theorem envelope_maximum {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) (u : ℝ) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    angular R u-lam*u≤envelope lam R := by
  have h:=angular_le_tangent hR (optimizer_mem hR hlam hp) hu
  rw [optimizer_stationary hR hlam hp] at h
  unfold envelope
  nlinarith only [h]

theorem envelope_isGreatest {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)≤1) :
    IsGreatest ((fun u=>angular R u-lam*u) '' Set.Icc (0 : ℝ) (1/2)) (envelope lam R) := by
  constructor
  · exact ⟨optimizer lam R,optimizer_mem hR hlam hp,rfl⟩
  · rintro z ⟨u,hu,rfl⟩
    exact envelope_maximum hR hlam hp u hu

theorem price_radicand_pos {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)<1) : 0<(1+lam)^2-lam^2*R^2 := by
  have hR0 : 0<R := by linarith
  have h:=mul_pos (show 0<1-lam*(R-1) by linarith)
    (show 0<1+lam+lam*R by positivity)
  nlinarith only [h]

theorem optimizerAngle_differentiableAt {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)<1) : DifferentiableAt ℝ (optimizerAngle lam) R := by
  have hR0 : 0<R := by linarith
  have hn:=((((hasDerivAt_id R).pow 2).add_const 1).const_mul lam).add_const 1
  have hd:=(hasDerivAt_id R).mul_const (1+2*lam)
  have hc : DifferentiableAt ℝ (phaseCos lam) R :=
    (hn.div hd (by positivity : R*(1+2*lam)≠0)).differentiableAt
  have hb:=phaseCos_bounds hR hlam hp.le
  have hs:=phaseCos_lt_one hR hlam hp
  exact ((Real.hasDerivAt_arccos (by linarith : phaseCos lam R≠-1)
    (by linarith : phaseCos lam R≠1)).comp R hc.hasDerivAt).differentiableAt

theorem envelope_eq (lam R : ℝ) :
    envelope lam R=Ecore R (optimizerAngle lam R)-lam*optimizerAngle lam R/Real.pi := by
  unfold envelope angular
  rw [optimizer_angle_mul]
  unfold optimizer
  ring

theorem envelope_factor {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)<1) :
    -Real.sin (optimizerAngle lam R)/(Real.pi*Eden R (optimizerAngle lam R))=first lam R := by
  have hR0 : 0<R := by linarith
  have hfac : 0<1+2*lam := by positivity
  have hq:=profileRoot_pos (j:=0) (c:=1) (T:=R) (by norm_num) (by simpa using hR)
  have hq2 : profileRoot 0 1 R^2=R^2-1 := by
    simpa only [profileRoot,sub_zero,one_pow] using
      Real.sq_sqrt (show 0≤R^2-1 by nlinarith)
  have hQ:=price_radicand_pos hR hlam hp
  have hz : 0<priceRoot 0 ((1+lam)^2) lam R := by
    simpa only [priceRoot,sub_zero] using Real.sqrt_pos.2 hQ
  have hz2 : priceRoot 0 ((1+lam)^2) lam R^2=(1+lam)^2-lam^2*R^2 := by
    simpa only [priceRoot,sub_zero] using Real.sq_sqrt hQ.le
  have hs:=optimizer_sin_nonneg lam R
  have hprod : Real.sin (optimizerAngle lam R)*(R*(1+2*lam))=
      profileRoot 0 1 R*priceRoot 0 ((1+lam)^2) lam R := by
    apply nonneg_eq_of_sq_eq (by positivity) (by positivity)
    calc
      _ = Real.sin (optimizerAngle lam R)^2*(R*(1+2*lam))^2 := by ring
      _ = (R^2-1)*((1+lam)^2-lam^2*R^2) := optimizer_sine_identity hR hlam hp.le
      _ = _ := by rw [mul_pow,hq2,hz2]
  have hs' : Real.sin (optimizerAngle lam R)=
      profileRoot 0 1 R*priceRoot 0 ((1+lam)^2) lam R/(R*(1+2*lam)) :=
    (eq_div_iff (mul_ne_zero hR0.ne' hfac.ne')).2 hprod
  rw [hs',optimizer_den hR hlam hp.le,←hq2]
  unfold first pricedFirst profileFirst
  simp only [sub_zero]
  field_simp [hR0.ne',hfac.ne',hq.ne',Real.pi_ne_zero]

theorem hasDerivAt_envelope {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)<1) : HasDerivAt (envelope lam) (first lam R) R := by
  have hb:=(optimizerAngle_differentiableAt hR hlam hp).hasDerivAt
  have hs:=optimizer_stationary hR hlam hp.le
  unfold angularFirst at hs
  rw [optimizer_angle_mul] at hs
  have hD:=Eden_pos hR (b:=optimizerAngle lam R)
  have hstation:=(div_eq_iff hD.ne').mp hs
  have hc:=hasDerivAt_Ecore_comp (hasDerivAt_id R) hb hR
  have hd:=hc.sub ((hb.const_mul lam).div_const Real.pi)
  have hvalue :
      ((R*Real.cos (optimizerAngle lam R)-1)*deriv (optimizerAngle lam) R-
        Real.sin (optimizerAngle lam R)*1)/(Real.pi*Eden R (optimizerAngle lam R))-
        lam*deriv (optimizerAngle lam) R/Real.pi=first lam R := by
    rw [hstation]
    calc
      _ = -Real.sin (optimizerAngle lam R)/(Real.pi*Eden R (optimizerAngle lam R)) := by
        field_simp [Real.pi_ne_zero,hD.ne']
        ring
      _ = _ := envelope_factor hR hlam hp
  have he : envelope lam=(fun x=>Ecore x (optimizerAngle lam x)-lam*optimizerAngle lam x/Real.pi) :=
    funext (envelope_eq lam)
  rw [he]
  convert hd using 1 <;> try rfl
  exact hvalue.symm

theorem hasDerivAt_first {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam)
    (hp : lam*(R-1)<1) : HasDerivAt (first lam) (second lam R) R := by
  exact hasDerivAt_pricedFirst (by simpa using hR)
    (by simpa only [sub_zero] using price_radicand_pos hR hlam hp)

theorem envelope_continuousAt {lam R : ℝ} (hR : 1<R) (hlam : 0≤lam) :
    ContinuousAt (envelope lam) R := by
  have hR0 : 0<R := by linarith
  have hc : ContinuousAt (phaseCos lam) R :=
    (((((continuousAt_id.pow 2).add_const 1).const_mul lam).add_const 1).div
      (continuousAt_id.mul_const (1+2*lam)) (by positivity))
  have hb : ContinuousAt (optimizerAngle lam) R :=
    Real.continuous_arccos.continuousAt.comp hc
  have hs:=Real.continuous_sin.continuousAt.comp hb
  have hcos:=Real.continuous_cos.continuousAt.comp hb
  have hden : R-Real.cos (optimizerAngle lam R)≠0 := by
    linarith [Real.cos_le_one (optimizerAngle lam R)]
  have hquot:=hs.div (continuousAt_id.sub hcos) hden
  have he : envelope lam=(fun x=>Ecore x (optimizerAngle lam x)-lam*optimizerAngle lam x/Real.pi) :=
    funext (envelope_eq lam)
  rw [he]
  exact ((Real.continuous_arctan.continuousAt.comp hquot).div_const Real.pi).sub
    ((hb.const_mul lam).div_const Real.pi)

/-- The repeated-normal price uses the one original owner arc and the
single endpoint chord phase. The factor two is the proved resource cost. -/
def H (η T : ℝ) : ℝ := envelope (2*η) (T/2)
def HFirst (η T : ℝ) : ℝ := first (2*η) (T/2)/2
def HSecond (η T : ℝ) : ℝ := second (2*η) (T/2)/4
def delta (η T : ℝ) : ℝ := optimizer (2*η) (T/2)
def Q (η T : ℝ) : ℝ := (1+2*η)^2-η^2*T^2
def ratio (η T : ℝ) : ℝ := 1/T+T/(T^2-4)+T*η^2/Q η T

theorem delta_mem {η T : ℝ} (hT : 2<T) (hη : 0≤η)
    (hp : η*(T-2)≤1) : delta η T∈Set.Icc (0 : ℝ) (1/2) := by
  exact optimizer_mem (by linarith) (by linarith) (by nlinarith only [hp])

theorem H_maximum {η T : ℝ} (hT : 2<T) (hη : 0≤η)
    (hp : η*(T-2)≤1) (u : ℝ) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (T/2) (Real.pi*u)-2*η*u≤H η T := by
  exact envelope_maximum (by linarith) (by linarith) (by nlinarith only [hp]) u hu

theorem H_isGreatest {η T : ℝ} (hT : 2<T) (hη : 0≤η)
    (hp : η*(T-2)≤1) :
    IsGreatest ((fun u=>Ecore (T/2) (Real.pi*u)-2*η*u) '' Set.Icc (0 : ℝ) (1/2))
      (H η T) := by
  exact envelope_isGreatest (by linarith) (by linarith) (by nlinarith only [hp])

theorem H_attained (η T : ℝ) :
    H η T=Ecore (T/2) (Real.pi*delta η T)-2*η*delta η T := rfl

theorem hasDerivAt_H {η T : ℝ} (hT : 2<T) (hη : 0≤η)
    (hp : η*(T-2)<1) : HasDerivAt (H η) (HFirst η T) T := by
  have hd:=(hasDerivAt_envelope (show 1<T/2 by linarith)
    (show 0≤2*η by linarith) (show 2*η*(T/2-1)<1 by nlinarith only [hp])).comp T
      ((hasDerivAt_id T).div_const 2)
  convert hd using 1 <;> first | rfl | (unfold HFirst;ring)

theorem hasDerivAt_HFirst {η T : ℝ} (hT : 2<T) (hη : 0≤η)
    (hp : η*(T-2)<1) : HasDerivAt (HFirst η) (HSecond η T) T := by
  have hd:=((hasDerivAt_first (show 1<T/2 by linarith)
    (show 0≤2*η by linarith) (show 2*η*(T/2-1)<1 by nlinarith only [hp])).comp T
      ((hasDerivAt_id T).div_const 2)).div_const 2
  convert hd using 1 <;> first | rfl | (unfold HSecond;ring)

theorem H_continuousAt {η T : ℝ} (hT : 2<T) (hη : 0≤η) : ContinuousAt (H η) T := by
  change ContinuousAt (envelope (2*η) ∘ fun x : ℝ=>x/2) T
  exact ContinuousAt.comp (g := envelope (2*η)) (f := fun x : ℝ=>x/2)
    (envelope_continuousAt (by linarith : 1<T/2) (by linarith : 0≤2*η))
    (continuousAt_id.div_const 2)

theorem HFirst_neg {η T : ℝ} (hT : 2<T) (hQ : 0<Q η T) : HFirst η T<0 := by
  have hq : 0<(1+2*η)^2-(2*η)^2*(T/2-0)^2 := by
    convert hQ using 1; unfold Q; ring
  exact div_neg_of_neg_of_pos
    (pricedFirst_neg (by linarith : 1<T/2-0) hq) (by norm_num)

theorem scaled_ratio {η T : ℝ} (hT : 2<T) (hQ : 0<Q η T) :
    pricedRatio 0 ((1+2*η)^2) (2*η) (T/2)/2=ratio η T := by
  have hT0 : T≠0 := by linarith
  have hT2 : T^2-4≠0 := by nlinarith
  have he : (1+2*η)^2-(2*η)^2*(T/2-0)^2=Q η T := by unfold Q;ring
  unfold pricedRatio
  rw [he]
  unfold comparisonB ratio
  simp only [sub_zero]
  rw [show (T/2)^2-1=(T^2-4)/4 by ring]
  field_simp [hT0,hT2,hQ.ne']
  ring

theorem HSecond_eq {η T : ℝ} (hT : 2<T) (hQ : 0<Q η T) :
    HSecond η T=-HFirst η T*ratio η T := by
  rw [←scaled_ratio hT hQ]
  unfold HSecond HFirst second first pricedSecond
  ring

theorem HFirst_eq_G {η T : ℝ} (hT : 2<T) :
    HFirst η T=priceRoot 0 ((1+2*η)^2) η T*profileFirst 0 2 T := by
  have hT0 : 0<T := by linarith
  have hQ : priceRoot 0 ((1+2*η)^2) (2*η) (T/2)=
      priceRoot 0 ((1+2*η)^2) η T := by
    unfold priceRoot
    congr 1
    ring
  have hs : profileRoot 0 1 (T/2)=profileRoot 0 2 T/2 := by
    have h0:=Real.sqrt_nonneg ((T/2-0)^2-(1 : ℝ)^2)
    have h1:=Real.sqrt_nonneg ((T-0)^2-(2 : ℝ)^2)
    have hsq0:=Real.sq_sqrt (show 0≤(T/2-0)^2-(1 : ℝ)^2 by nlinarith)
    have hsq1:=Real.sq_sqrt (show 0≤(T-0)^2-(2 : ℝ)^2 by nlinarith)
    apply nonneg_eq_of_sq_eq h0 (div_nonneg h1 (by norm_num))
    rw [div_pow,hsq0,hsq1]
    ring
  have hp : 0<profileRoot 0 2 T:=profileRoot_pos (by norm_num) (by simpa using hT)
  unfold HFirst first pricedFirst
  rw [hQ]
  unfold profileFirst
  rw [hs]
  simp only [sub_zero]
  field_simp [hT0.ne',hp.ne',Real.pi_ne_zero]

end
end DiskCovering.N23.Lower.Geometry.NNEnvelope
