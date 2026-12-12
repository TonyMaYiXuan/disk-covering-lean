module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityAngular

@[expose] public section

/-! Explicit optimizers for the E and J prices. Their membership, stationarity,
and global maximality are proved for the full physical chord-angle interval.
The definition of an envelope is thus an actual attained maximum. -/
namespace DiskCovering.Energy.SupportCapacity

noncomputable section

def JphaseScale (η T : ℝ) : ℝ := Real.sqrt (((T-2)^2-1)/(1-η^2))

def phaseCos : PricedKind → ℝ → ℝ → ℝ
  | .E,η,T => (η*((T-1)^2+1)+1)/((T-1)*(1+2*η))
  | .J,η,T => η*JphaseScale η T

def optimizerAngle (kind : PricedKind) (η T : ℝ) : ℝ := Real.arccos (phaseCos kind η T)
def optimizer (kind : PricedKind) (η T : ℝ) : ℝ := optimizerAngle kind η T/Real.pi
def envelopeProfile (kind : PricedKind) (η T : ℝ) : ℝ :=
  angularCapacity kind T (optimizer kind η T)-η*optimizer kind η T

theorem local_price_lt_one {T η : ℝ} (hT : 3 < T) (_hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) : η < 1 := by
  by_contra hn
  have hη1 : 1 ≤ η := le_of_not_gt hn
  have hm := mul_le_mul_of_nonneg_right hη1 (show 0 ≤ T-2 by linarith)
  nlinarith

theorem price_square_den_pos {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) : 0 < 1-η^2 := by
  have hη1 := local_price_lt_one hT hη0 hp
  have h := mul_pos (sub_pos.mpr hη1) (show 0 < 1+η by positivity)
  nlinarith

theorem JphaseScale_facts {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) :
    0 < JphaseScale η T ∧ (JphaseScale η T)^2*(1-η^2)=(T-2)^2-1 := by
  have hden := price_square_den_pos hT hη0 hp
  have hnum : 0 < (T-2)^2-1 := by nlinarith
  have hrad : 0 < ((T-2)^2-1)/(1-η^2) := div_pos hnum hden
  have hq : (JphaseScale η T)^2=((T-2)^2-1)/(1-η^2) := Real.sq_sqrt hrad.le
  exact ⟨Real.sqrt_pos.2 hrad,(eq_div_iff hden.ne').mp hq⟩

theorem phaseCos_bounds (kind : PricedKind) {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) : 0 ≤ phaseCos kind η T ∧ phaseCos kind η T ≤ 1 := by
  cases kind with
  | E =>
    have hR0 : 0 < T-1 := by linarith
    have hden : 0 < (T-1)*(1+2*η) := by positivity
    have hpos : 0 ≤ phaseCos .E η T := by unfold phaseCos; positivity
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ T-2 by linarith) (show η*(T-2)-1 ≤ 0 by linarith)
    refine ⟨hpos,?_⟩
    unfold phaseCos
    apply (div_le_one hden).2
    nlinarith
  | J =>
    obtain ⟨hq,hq2⟩ := JphaseScale_facts hT hη0 hp
    have hden := price_square_den_pos hT hη0 hp
    have hz : 0 ≤ η*(T-2) := mul_nonneg hη0 (by linarith)
    have hsq : (η*(T-2))^2 ≤ 1 := by
      have h := mul_le_mul hp hp hz (by norm_num : (0 : ℝ) ≤ 1)
      nlinarith
    have hprod : 0 ≤ (1-η^2)*(1-(η*JphaseScale η T)^2) := by
      nlinarith [congrArg (fun q : ℝ => η^2*q) hq2]
    have hfactor : 0 ≤ 1-(η*JphaseScale η T)^2 :=
      nonneg_of_mul_nonneg_right hprod hden
    have hpos : 0 ≤ phaseCos .J η T := by unfold phaseCos; positivity
    exact ⟨hpos,nonneg_le_of_sq_le hpos (by norm_num) (by
      change (η*JphaseScale η T)^2 ≤ (1 : ℝ)^2
      nlinarith)⟩

theorem phaseCos_lt_one (kind : PricedKind) {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) < 1) : phaseCos kind η T < 1 := by
  cases kind with
  | E =>
    have hR0 : 0 < T-1 := by linarith
    have hden : 0 < (T-1)*(1+2*η) := by positivity
    have hmul := mul_neg_of_pos_of_neg
      (show 0 < T-2 by linarith) (show η*(T-2)-1 < 0 by linarith)
    unfold phaseCos
    apply (div_lt_one hden).2
    nlinarith
  | J =>
    obtain ⟨hq,hq2⟩ := JphaseScale_facts hT hη0 hp.le
    have hden := price_square_den_pos hT hη0 hp.le
    have hz : 0 ≤ η*(T-2) := mul_nonneg hη0 (by linarith)
    have hsq : (η*(T-2))^2 < 1 := by
      have h := mul_pos (sub_pos.mpr hp) (show 0 < 1+η*(T-2) by linarith)
      nlinarith
    have hprod : 0 < (1-η^2)*(1-(η*JphaseScale η T)^2) := by
      nlinarith [congrArg (fun q : ℝ => η^2*q) hq2]
    have hfactor : 0 < 1-(η*JphaseScale η T)^2 :=
      pos_of_mul_pos_right hprod hden.le
    exact nonneg_lt_of_sq_lt (phaseCos_bounds .J hT hη0 hp.le).1 (by norm_num) (by
      change (η*JphaseScale η T)^2 < (1 : ℝ)^2
      nlinarith)

theorem optimizer_angle_mul (kind : PricedKind) (η T : ℝ) :
    Real.pi*optimizer kind η T=optimizerAngle kind η T := by
  unfold optimizer
  field_simp [Real.pi_ne_zero]

theorem optimizer_cos (kind : PricedKind) {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) : Real.cos (optimizerAngle kind η T)=phaseCos kind η T := by
  have hc := phaseCos_bounds kind hT hη0 hp
  exact Real.cos_arccos (by linarith [hc.1]) hc.2

theorem optimizer_sin_nonneg (kind : PricedKind) (η T : ℝ) :
    0 ≤ Real.sin (optimizerAngle kind η T) := by
  rw [optimizerAngle,Real.sin_arccos]
  exact Real.sqrt_nonneg _

theorem optimizer_mem (kind : PricedKind) {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) : optimizer kind η T ∈ Set.Icc (0 : ℝ) (1/2) := by
  have h0 := Real.arccos_nonneg (phaseCos kind η T)
  have hh := Real.arccos_le_pi_div_two.2 (phaseCos_bounds kind hT hη0 hp).1
  constructor
  · exact div_nonneg h0 Real.pi_pos.le
  · apply (div_le_iff₀ Real.pi_pos).2
    change Real.arccos (phaseCos kind η T) ≤ (1/2 : ℝ)*Real.pi
    linarith

theorem E_optimizer_den {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) :
    Eden (T-1) (optimizerAngle .E η T)=((T-1)^2-1)/(1+2*η) := by
  unfold Eden
  rw [optimizer_cos .E hT hη0 hp]
  unfold phaseCos
  have hR : T-1 ≠ 0 := by linarith
  have hη : 1+2*η ≠ 0 := by positivity
  field_simp [hR,hη]
  ring

theorem E_optimizer_sine_identity {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) :
    (Real.sin (optimizerAngle .E η T))^2*((T-1)*(1+2*η))^2 =
      ((T-1)^2-1)*((1+η)^2-η^2*(T-1)^2) := by
  have hcircle := Real.sin_sq_add_cos_sq (optimizerAngle .E η T)
  rw [optimizer_cos .E hT hη0 hp] at hcircle
  have hR : T-1 ≠ 0 := by linarith
  have hη : 1+2*η ≠ 0 := by positivity
  have hid : (1-(phaseCos .E η T)^2)*((T-1)*(1+2*η))^2 =
      ((T-1)^2-1)*((1+η)^2-η^2*(T-1)^2) := by
    unfold phaseCos
    field_simp [hR,hη]
    ring
  rw [show (Real.sin (optimizerAngle .E η T))^2=1-(phaseCos .E η T)^2 by linarith]
  exact hid

theorem J_optimizer_root {T η : ℝ} (hT : 3 < T) (hη0 : 0 ≤ η)
    (hp : η*(T-2) ≤ 1) : Jroot (T-2) (optimizerAngle .J η T)=JphaseScale η T := by
  obtain ⟨hq,hq2⟩ := JphaseScale_facts hT hη0 hp
  have hroot := Jroot_pos (show 1 < T-2 by linarith) (b := optimizerAngle .J η T)
  have hroot2 : (Jroot (T-2) (optimizerAngle .J η T))^2 =
      (T-2)^2-(Real.sin (optimizerAngle .J η T))^2 :=
    Real.sq_sqrt (J_radicand_pos (show 1 < T-2 by linarith)).le
  have hcircle := Real.sin_sq_add_cos_sq (optimizerAngle .J η T)
  rw [optimizer_cos .J hT hη0 hp] at hcircle
  simp only [phaseCos,mul_pow] at hcircle
  exact nonneg_eq_of_sq_eq hroot.le hq.le (by nlinarith)

theorem optimizer_stationary (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) ≤ 1) :
    angularFirst kind T (optimizer kind η T)=η := by
  cases kind with
  | E =>
    change ((T-1)*Real.cos (Real.pi*optimizer .E η T)-1)/
      Eden (T-1) (Real.pi*optimizer .E η T)=η
    rw [optimizer_angle_mul]
    apply (div_eq_iff (Eden_pos (show 1 < T-1 by linarith)).ne').2
    unfold Eden
    rw [optimizer_cos .E hT hη0 hp]
    unfold phaseCos
    field_simp [show T-1 ≠ 0 by linarith,show 1+2*η ≠ 0 by positivity]
    ring
  | J =>
    change Real.cos (Real.pi*optimizer .J η T)/Jroot (T-2) (Real.pi*optimizer .J η T)=η
    rw [optimizer_angle_mul,J_optimizer_root hT hη0 hp,optimizer_cos .J hT hη0 hp]
    have hq := (JphaseScale_facts hT hη0 hp).1
    simp only [phaseCos]
    field_simp [hq.ne']

theorem envelopeProfile_maximum (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) ≤ 1)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    angularCapacity kind T u-η*u ≤ envelopeProfile kind η T :=
  angular_priced_maximum kind hT (optimizer_mem kind hT hη0 hp)
    (optimizer_stationary kind hT hη0 hp) u hu

theorem envelopeProfile_attained (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) ≤ 1) :
    ∃ u ∈ Set.Icc (0 : ℝ) (1/2),
      envelopeProfile kind η T=angularCapacity kind T u-η*u :=
  ⟨optimizer kind η T,optimizer_mem kind hT hη0 hp,rfl⟩

theorem envelopeProfile_isGreatest (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) ≤ 1) :
    IsGreatest ((fun u => angularCapacity kind T u-η*u) '' Set.Icc (0 : ℝ) (1/2))
      (envelopeProfile kind η T) := by
  constructor
  · exact ⟨optimizer kind η T,optimizer_mem kind hT hη0 hp,rfl⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact envelopeProfile_maximum kind hT hη0 hp u hu

theorem envelopeProfile_eq_of_stationary (kind : PricedKind) {T η u : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) (hs : angularFirst kind T u=η) :
    envelopeProfile kind η T=angularCapacity kind T u-η*u := by
  apply le_antisymm
  · exact angular_priced_maximum kind hT hu hs _ (optimizer_mem kind hT hη0 hp)
  · exact envelopeProfile_maximum kind hT hη0 hp u hu

theorem optimizerAngle_differentiableAt (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) < 1) :
    DifferentiableAt ℝ (optimizerAngle kind η) T := by
  have hcos : DifferentiableAt ℝ (phaseCos kind η) T := by
    cases kind with
    | E =>
      have hR0 : 0 < T-1 := by linarith
      have hR := (hasDerivAt_id T).sub_const 1
      have hn := (((hR.pow 2).add_const 1).const_mul η).add_const 1
      have hd := hR.mul_const (1+2*η)
      exact (hn.div hd (by positivity : (T-1)*(1+2*η) ≠ 0)).differentiableAt
    | J =>
      have hden := price_square_den_pos hT hη0 hp.le
      have hrad : 0 < ((T-2)^2-1)/(1-η^2) := div_pos (by nlinarith) hden
      have h := (((((hasDerivAt_id T).sub_const 2).pow 2).sub_const 1).div_const (1-η^2)).sqrt hrad.ne'
      exact (h.const_mul η).differentiableAt
  have hbounds := phaseCos_bounds kind hT hη0 hp.le
  have hstrict := phaseCos_lt_one kind hT hη0 hp
  exact ((Real.hasDerivAt_arccos (by linarith : phaseCos kind η T ≠ -1)
    (by linarith : phaseCos kind η T ≠ 1)).comp T hcos.hasDerivAt).differentiableAt

theorem local_price_radicand_pos (kind : PricedKind) {T η : ℝ}
    (hT : 3 < T) (hη0 : 0 ≤ η) (hp : η*(T-2) < 1) :
    0 < (priceFactor kind η)^2-η^2*(T-(kind.shift : ℝ))^2 := by
  have hbase : 0 < 1-η*(T-2) := by linarith
  have hT1 : 0 < T-1 := by linarith
  have hT2 : 0 < T-2 := by linarith
  cases kind with
  | E =>
    have h := mul_pos hbase (show 0 < 1+η+η*(T-1) by positivity)
    simp only [priceFactor,PricedKind.shift,Nat.cast_one]
    nlinarith
  | J =>
    have h := mul_pos hbase (show 0 < 1+η*(T-2) by positivity)
    simp only [priceFactor,PricedKind.shift,Nat.cast_ofNat]
    nlinarith

theorem envelopeProfile_E (η : ℝ) : envelopeProfile .E η = fun T =>
    Ecore (T-1) (optimizerAngle .E η T)-η*optimizerAngle .E η T/Real.pi := by
  funext T
  simp only [envelopeProfile,angularCapacity]
  rw [optimizer_angle_mul]
  unfold optimizer
  ring

theorem envelopeProfile_J (η : ℝ) : envelopeProfile .J η = fun T =>
    Jcore (T-2) (optimizerAngle .J η T)-η*optimizerAngle .J η T/Real.pi := by
  funext T
  simp only [envelopeProfile,angularCapacity]
  rw [optimizer_angle_mul]
  unfold optimizer
  ring

end
end DiskCovering.Energy.SupportCapacity
