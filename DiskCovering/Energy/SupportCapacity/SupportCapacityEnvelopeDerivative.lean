module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityOptimizer

@[expose] public section

/-! Stationarity cancels the derivative of the actual optimal phase. The
remaining expression is normalized by exact square identities, giving the
same pricedFirst already differentiated in SupportCapacityPrice. -/
namespace DiskCovering.Energy.SupportCapacity

noncomputable section

theorem E_envelope_factor {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) < 1) :
    -Real.sin (optimizerAngle .E η T)/(Real.pi*Eden (T-1) (optimizerAngle .E η T)) =
      pricedFirst 1 ((1+η)^2) η T := by
  have hR : 0 < T-1 := by linarith
  have hfac : 0 < 1+2*η := by positivity
  have hq := profileRoot_pos (j := 1) (c := 1) (T := T) (by norm_num) (by linarith)
  have hq2 : (profileRoot 1 1 T)^2=(T-1)^2-1 := by
    simpa only [profileRoot,one_pow] using Real.sq_sqrt (show 0 ≤ (T-1)^2-1 by nlinarith)
  have hQ : 0 < (1+η)^2-η^2*(T-1)^2 := by
    simpa only [priceFactor,PricedKind.shift,Nat.cast_one] using
      local_price_radicand_pos .E hT hη0 hp
  have hz : 0 < priceRoot 1 ((1+η)^2) η T := Real.sqrt_pos.2 hQ
  have hz2 : (priceRoot 1 ((1+η)^2) η T)^2=(1+η)^2-η^2*(T-1)^2 := Real.sq_sqrt hQ.le
  have hsin := optimizer_sin_nonneg .E η T
  have hprod : Real.sin (optimizerAngle .E η T)*((T-1)*(1+2*η)) =
      profileRoot 1 1 T*priceRoot 1 ((1+η)^2) η T := by
    apply nonneg_eq_of_sq_eq (by positivity) (by positivity)
    calc
      _ = (Real.sin (optimizerAngle .E η T))^2*((T-1)*(1+2*η))^2 := by ring
      _ = ((T-1)^2-1)*((1+η)^2-η^2*(T-1)^2) := E_optimizer_sine_identity hT hη0 hp.le
      _ = _ := by rw [mul_pow,hq2,hz2]
  have hs : Real.sin (optimizerAngle .E η T) =
      (profileRoot 1 1 T*priceRoot 1 ((1+η)^2) η T)/((T-1)*(1+2*η)) :=
    (eq_div_iff (mul_ne_zero hR.ne' hfac.ne')).2 hprod
  rw [hs,E_optimizer_den hT hη0 hp.le,← hq2]
  unfold pricedFirst profileFirst
  field_simp [hR.ne',hfac.ne',hq.ne',Real.pi_ne_zero]

theorem J_envelope_factor {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) < 1) :
    -Real.sin (optimizerAngle .J η T)/(Real.pi*(T-2)*Jroot (T-2) (optimizerAngle .J η T)) =
      pricedFirst 2 1 η T := by
  have hX : 0 < T-2 := by linarith
  have hq := profileRoot_pos (j := 2) (c := 1) (T := T) (by norm_num) (by linarith)
  have hq2 : (profileRoot 2 1 T)^2=(T-2)^2-1 := by
    simpa only [profileRoot,one_pow] using Real.sq_sqrt (show 0 ≤ (T-2)^2-1 by nlinarith)
  have hQ : 0 < 1-η^2*(T-2)^2 := by
    simpa only [priceFactor,PricedKind.shift,Nat.cast_ofNat,one_pow] using
      local_price_radicand_pos .J hT hη0 hp
  have hz : 0 < priceRoot 2 1 η T := Real.sqrt_pos.2 hQ
  have hz2 : (priceRoot 2 1 η T)^2=1-η^2*(T-2)^2 := Real.sq_sqrt hQ.le
  obtain ⟨hH,hH2⟩ := JphaseScale_facts hT hη0 hp.le
  have hcircle := Real.sin_sq_add_cos_sq (optimizerAngle .J η T)
  rw [optimizer_cos .J hT hη0 hp.le] at hcircle
  simp only [phaseCos,mul_pow] at hcircle
  have hs2 : (Real.sin (optimizerAngle .J η T))^2=1-η^2*(JphaseScale η T)^2 := by linarith
  have hX2 : (T-2)^2=1+(JphaseScale η T)^2*(1-η^2) := by linarith
  have hsin := optimizer_sin_nonneg .J η T
  have hprod : Real.sin (optimizerAngle .J η T)*profileRoot 2 1 T =
      priceRoot 2 1 η T*JphaseScale η T := by
    apply nonneg_eq_of_sq_eq (by positivity) (by positivity)
    simp only [mul_pow,hq2,hz2,hs2,hX2]
    ring
  have hs : Real.sin (optimizerAngle .J η T)=
      priceRoot 2 1 η T*JphaseScale η T/profileRoot 2 1 T := (eq_div_iff hq.ne').2 hprod
  rw [hs,J_optimizer_root hT hη0 hp.le]
  unfold pricedFirst profileFirst
  field_simp [hX.ne',hq.ne',hH.ne',Real.pi_ne_zero]

theorem hasDerivAt_envelopeProfile (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) < 1) :
    HasDerivAt (envelopeProfile kind η)
      (pricedFirst kind.shift ((priceFactor kind η)^2) η T) T := by
  have hb := (optimizerAngle_differentiableAt kind hT hη0 hp).hasDerivAt
  have hs := optimizer_stationary kind hT hη0 hp.le
  cases kind with
  | E =>
    have hD := Eden_pos (show 1 < T-1 by linarith) (b := optimizerAngle .E η T)
    change ((T-1)*Real.cos (Real.pi*optimizer .E η T)-1)/
      Eden (T-1) (Real.pi*optimizer .E η T)=η at hs
    rw [optimizer_angle_mul] at hs
    have hstation := (div_eq_iff hD.ne').mp hs
    have hc := hasDerivAt_Ecore_comp ((hasDerivAt_id T).sub_const 1) hb
      (by simpa only [id_eq] using (show 1 < T-1 by linarith))
    have hd := hc.sub ((hb.const_mul η).div_const Real.pi)
    have hvalue :
        (((T-1)*Real.cos (optimizerAngle .E η T)-1)*deriv (optimizerAngle .E η) T-
          Real.sin (optimizerAngle .E η T)*1)/(Real.pi*Eden (T-1) (optimizerAngle .E η T))-
          η*deriv (optimizerAngle .E η) T/Real.pi = pricedFirst 1 ((1+η)^2) η T := by
      rw [hstation]
      calc
        _ = -Real.sin (optimizerAngle .E η T)/(Real.pi*Eden (T-1) (optimizerAngle .E η T)) := by
          field_simp [Real.pi_ne_zero,hD.ne']
          ring
        _ = _ := E_envelope_factor hT hη0 hp
    rw [envelopeProfile_E]
    convert hd using 1 <;> try rfl
    simpa only [priceFactor,PricedKind.shift,Nat.cast_one,id_eq] using hvalue.symm
  | J =>
    have hq := Jroot_pos (show 1 < T-2 by linarith) (b := optimizerAngle .J η T)
    have hX : T-2 ≠ 0 := by linarith
    change Real.cos (Real.pi*optimizer .J η T)/Jroot (T-2) (Real.pi*optimizer .J η T)=η at hs
    rw [optimizer_angle_mul] at hs
    have hstation := (div_eq_iff hq.ne').mp hs
    have hc := hasDerivAt_Jcore_comp ((hasDerivAt_id T).sub_const 2) hb
      (by simpa only [id_eq] using (show 1 < T-2 by linarith))
    have hd := hc.sub ((hb.const_mul η).div_const Real.pi)
    have hvalue :
        ((T-2)*Real.cos (optimizerAngle .J η T)*deriv (optimizerAngle .J η) T-
          Real.sin (optimizerAngle .J η T)*1)/(Real.pi*(T-2)*Jroot (T-2) (optimizerAngle .J η T))-
          η*deriv (optimizerAngle .J η) T/Real.pi = pricedFirst 2 1 η T := by
      rw [hstation]
      calc
        _ = -Real.sin (optimizerAngle .J η T)/(Real.pi*(T-2)*Jroot (T-2) (optimizerAngle .J η T)) := by
          field_simp [Real.pi_ne_zero,hX,hq.ne']
          ring
        _ = _ := J_envelope_factor hT hη0 hp
    rw [envelopeProfile_J]
    convert hd using 1 <;> try rfl
    simpa only [priceFactor,PricedKind.shift,Nat.cast_ofNat,one_pow,id_eq] using hvalue.symm

theorem phaseCos_continuousAt (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) : ContinuousAt (phaseCos kind η) T := by
  cases kind with
  | E =>
    have hR0 : 0 < T-1 := by linarith
    have hR : ContinuousAt (fun x : ℝ => x-1) T := continuousAt_id.sub_const 1
    exact ((((hR.pow 2).add_const 1).const_mul η).add_const 1).div
      (hR.mul_const (1+2*η)) (by positivity)
  | J =>
    exact (((((continuousAt_id.sub_const (2 : ℝ)).pow 2).sub_const 1).div_const (1-η^2)).sqrt).const_mul η

theorem envelopeProfile_continuousAt (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) : ContinuousAt (envelopeProfile kind η) T := by
  have hb : ContinuousAt (optimizerAngle kind η) T :=
    Real.continuous_arccos.continuousAt.comp (phaseCos_continuousAt kind hT hη0)
  cases kind with
  | E =>
    have hs := Real.continuous_sin.continuousAt.comp hb
    have hc := Real.continuous_cos.continuousAt.comp hb
    have hden : T-1-Real.cos (optimizerAngle .E η T) ≠ 0 := by
      linarith [Real.cos_le_one (optimizerAngle .E η T)]
    have hquot := hs.div ((continuousAt_id.sub_const (1 : ℝ)).sub hc) hden
    have hcore := (Real.continuous_arctan.continuousAt.comp hquot).div_const Real.pi
    rw [envelopeProfile_E]
    exact hcore.sub ((hb.const_mul η).div_const Real.pi)
  | J =>
    have hs := Real.continuous_sin.continuousAt.comp hb
    have hquot := hs.div (continuousAt_id.sub_const (2 : ℝ)) (by linarith : T-2 ≠ 0)
    have hcore := (Real.continuous_arcsin.continuousAt.comp hquot).div_const Real.pi
    rw [envelopeProfile_J]
    exact hcore.sub ((hb.const_mul η).div_const Real.pi)

end
end DiskCovering.Energy.SupportCapacity
