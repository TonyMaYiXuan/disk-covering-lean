module

public import DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! An exact certificate for one prescribed repeated-normal tangent.
The rational trial phase is not assumed stationary: angular concavity
pays its full error rectangle. The derivative enclosure uses the actual
attained maximum and the E-only envelope derivative proved separately. -/

namespace DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate
open Root (U gapCap upperRadiusQ)
open Energy.SupportCapacity Exact.Interval
open Energy.SupportCapacity.TangentCertificate

structure Certificate where
  eta : ℚ
  anchor : ℚ
  phase : ℚ
  value : ℚ
  bound : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  sinPhase : Bounds
  cosPhase : Bounds
  sinValue : Bounds
  cosValue : Bounds
  root : Bounds
  profileRoot : Bounds
  priceRoot : Bounds
  deriving DecidableEq,Repr

def radicand (d : Certificate) : Bounds :=
  subBounds (pointBounds (upperRadiusQ^2)) (nonnegativePowBounds d.sinAnchor 2)
def radial (d : Certificate) : Bounds :=
  scaleBounds (subBounds d.cosAnchor d.root) upperRadiusQ⁻¹
def radius (d : Certificate) : Bounds := scaleBounds (radial d) (1/2)
def profileRadicand (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (radius d) 2) (pointBounds 1)
def priceRadicand (d : Certificate) : Bounds :=
  subBounds (pointBounds ((1+2*d.eta)^2))
    (scaleBounds (nonnegativePowBounds (radius d) 2) ((2*d.eta)^2))
def phaseDen (d : Certificate) : Bounds :=
  addBounds (subBounds (nonnegativePowBounds (radius d) 2)
    (scaleBounds (mulBounds (radius d) d.cosPhase) 2)) (pointBounds 1)
def phaseSlope (d : Certificate) : Bounds :=
  mulBounds (subBounds (mulBounds (radius d) d.cosPhase) (pointBounds 1))
    (positiveInvBounds (phaseDen d))
def slopeDen (d : Certificate) : Bounds := mulBounds d.root d.profileRoot
def negativeSlope (d : Certificate) : Bounds :=
  mulBounds (mulBounds d.priceRoot d.sinAnchor) (positiveInvBounds (slopeDen d))
def phaseError (d : Certificate) : Bounds :=
  mulBounds (subBounds (phaseSlope d) (pointBounds (2*d.eta))) ⟨-d.phase,1/2-d.phase⟩

structure Facts (d : Certificate) : Prop where
  eta_nonneg : 0≤d.eta
  eta_le : d.eta≤3/10
  anchor_nonneg : 0≤d.anchor
  anchor_le : d.anchor≤1/2
  phase_nonneg : 0≤d.phase
  phase_le : d.phase≤1/2
  value_nonneg : 0≤d.value
  value_lt : d.value<1/2
  sinAnchor_nonneg : 0≤d.sinAnchor.lo
  sinAnchor_lt : d.sinAnchor.hi<upperRadiusQ
  root_check : CheckSqrt (radicand d) d.root
  root_pos : 0<d.root.lo
  radius_one : 1<(radius d).lo
  profile_check : CheckSqrt (profileRadicand d) d.profileRoot
  price_check : CheckSqrt (priceRadicand d) d.priceRoot
  sinPhase_nonneg : 0≤d.sinPhase.lo
  phaseDen_pos : 0<(phaseDen d).lo
  slopeDen_pos : 0<(slopeDen d).lo
  sinValue_nonneg : 0≤d.sinValue.lo
  cosValue_pos : 0<d.cosValue.lo
  quotient_pos : 0<(radius d).lo-d.cosPhase.hi
  value_gate : d.sinPhase.hi*d.cosValue.hi≤d.sinValue.lo*((radius d).lo-d.cosPhase.hi)
  envelope_gate : d.value-2*d.eta*d.phase+(phaseError d).hi≤d.bound
  slope_lower : 24/25≤(negativeSlope d).lo
  slope_upper : (negativeSlope d).hi≤1

/-- Explicit constructive decidability: no classical choice enters the
Boolean checker for this proposition-valued record. -/
instance (d : Certificate) : Decidable (Facts d) := by
  by_cases h : 0≤d.eta ∧ d.eta≤3/10 ∧ 0≤d.anchor ∧ d.anchor≤1/2 ∧
      0≤d.phase ∧ d.phase≤1/2 ∧ 0≤d.value ∧ d.value<1/2 ∧
      0≤d.sinAnchor.lo ∧ d.sinAnchor.hi<upperRadiusQ ∧
      CheckSqrt (radicand d) d.root ∧ 0<d.root.lo ∧ 1<(radius d).lo ∧
      CheckSqrt (profileRadicand d) d.profileRoot ∧
      CheckSqrt (priceRadicand d) d.priceRoot ∧ 0≤d.sinPhase.lo ∧
      0<(phaseDen d).lo ∧ 0<(slopeDen d).lo ∧
      0≤d.sinValue.lo ∧ 0<d.cosValue.lo ∧
      0<(radius d).lo-d.cosPhase.hi ∧
      d.sinPhase.hi*d.cosValue.hi≤d.sinValue.lo*((radius d).lo-d.cosPhase.hi) ∧
      d.value-2*d.eta*d.phase+(phaseError d).hi≤d.bound ∧
      24/25≤(negativeSlope d).lo ∧ (negativeSlope d).hi≤1
  · obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,
      h₁₅,h₁₆,h₁₇,h₁₈,h₁₉,h₂₀,h₂₁,h₂₂,h₂₃,h₂₄⟩:=h
    exact isTrue ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,
      h₁₅,h₁₆,h₁₇,h₁₈,h₁₉,h₂₀,h₂₁,h₂₂,h₂₃,h₂₄⟩
  · exact isFalse (fun hf=>h ⟨hf.eta_nonneg,hf.eta_le,hf.anchor_nonneg,hf.anchor_le,
      hf.phase_nonneg,hf.phase_le,hf.value_nonneg,hf.value_lt,hf.sinAnchor_nonneg,
      hf.sinAnchor_lt,hf.root_check,hf.root_pos,hf.radius_one,hf.profile_check,hf.price_check,
      hf.sinPhase_nonneg,hf.phaseDen_pos,hf.slopeDen_pos,hf.sinValue_nonneg,hf.cosValue_pos,
      hf.quotient_pos,hf.value_gate,hf.envelope_gate,hf.slope_lower,hf.slope_upper⟩)

def check (d : Certificate) : Bool :=
  decide (Facts d) && checkSinPi d.anchor d.sinAnchor && checkCosPi d.anchor d.cosAnchor &&
  checkSinPi d.phase d.sinPhase && checkCosPi d.phase d.cosPhase &&
  checkSinPi d.value d.sinValue && checkCosPi d.value d.cosValue

theorem check_facts {d : Certificate} (h : check d=true) : Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.1

noncomputable section

theorem trig_sound {d : Certificate} (h : check d=true) :
    Contains d.sinAnchor (Real.sin (Real.pi*(d.anchor : ℝ))) ∧
    Contains d.cosAnchor (Real.cos (Real.pi*(d.anchor : ℝ))) ∧
    Contains d.sinPhase (Real.sin (Real.pi*(d.phase : ℝ))) ∧
    Contains d.cosPhase (Real.cos (Real.pi*(d.phase : ℝ))) ∧
    Contains d.sinValue (Real.sin (Real.pi*(d.value : ℝ))) ∧
    Contains d.cosValue (Real.cos (Real.pi*(d.value : ℝ))) := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkSinPi_sound h.1.1.1.1.1.2,checkCosPi_sound h.1.1.1.1.2,
    checkSinPi_sound h.1.1.1.2,checkCosPi_sound h.1.1.2,
    checkSinPi_sound h.1.2,checkCosPi_sound h.2⟩

theorem eta_mem {d : Certificate} (h : check d=true) :
    (d.eta : ℝ)∈Set.Icc (0 : ℝ) (3/10) := by
  have hf:=check_facts h
  exact ⟨by exact_mod_cast hf.eta_nonneg,
    (by exact_mod_cast hf.eta_le : (d.eta : ℝ)≤((3/10 : ℚ) : ℝ)).trans_eq (by norm_num)⟩

theorem anchor_mem {d : Certificate} (h : check d=true) :
    (d.anchor : ℝ)∈Set.Ico 0 (maxArc U) := by
  have hf:=check_facts h
  have hs:=(trig_sound h).1
  have ha0 : (0 : ℝ)≤d.anchor := by exact_mod_cast hf.anchor_nonneg
  have ha1 : (d.anchor : ℝ)≤1/2 :=
    (by exact_mod_cast hf.anchor_le : (d.anchor : ℝ)≤((1/2 : ℚ) : ℝ)).trans_eq (by norm_num)
  have hsin : Real.sin (Real.pi*(d.anchor : ℝ))<U :=
    hs.2.trans_lt (by simpa only [U,outerRadius] using
      (by exact_mod_cast hf.sinAnchor_lt : (d.sinAnchor.hi : ℝ)<(upperRadiusQ : ℝ)))
  refine ⟨ha0,?_⟩
  by_contra! hn
  have he : Real.arcsin U≤Real.pi*(d.anchor : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mp at hn
    simpa only [maxArc,mul_comm] using hn
  have hh:=Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin U)
    (by nlinarith [Real.pi_pos] : Real.pi*(d.anchor : ℝ)≤Real.pi/2) he
  rw [Real.sin_arcsin (by linarith [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos])
    (by linarith [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter])] at hh
  linarith

theorem radial_sound {d : Certificate} (h : check d=true) :
    Contains (radial d) (radialT U d.anchor) ∧ Contains d.root (radialRoot U d.anchor) := by
  have hf:=check_facts h
  have ht:=trig_sound h
  have hr:=Exact.Interval.sqrt hf.root_check
    (subBounds_contains (pointBounds_contains (upperRadiusQ^2))
      (nonnegativePowBounds_contains hf.sinAnchor_nonneg ht.1 2))
  have hr' : Contains d.root (radialRoot U d.anchor) := by
    simpa only [radicand,radialRoot,U,Rat.cast_pow] using hr
  refine ⟨?_,hr'⟩
  have hh:=scaleBounds_contains (subBounds_contains ht.2.1 hr') upperRadiusQ⁻¹
  simpa only [radial,radialT,outerRadius,U,div_eq_mul_inv,Rat.cast_inv] using hh

theorem radius_sound {d : Certificate} (h : check d=true) :
    Contains (radius d) (radialT U d.anchor/2) := by
  have hh:=scaleBounds_contains (radial_sound h).1 (1/2 : ℚ)
  simpa only [radius,div_eq_mul_inv,Rat.cast_mul,Rat.cast_one,Rat.cast_inv,Rat.cast_ofNat,one_mul] using hh

theorem roots_sound {d : Certificate} (h : check d=true) :
    Contains d.profileRoot (Energy.SupportCapacity.profileRoot 0 1 (radialT U d.anchor/2)) ∧
    Contains d.priceRoot (Energy.SupportCapacity.priceRoot 0 ((1+2*(d.eta : ℝ))^2)
      (2*d.eta) (radialT U d.anchor/2)) := by
  have hf:=check_facts h
  have hx:=nonnegativePowBounds_contains (by linarith [hf.radius_one] : 0≤(radius d).lo)
    (radius_sound h) 2
  have hp:=Exact.Interval.sqrt hf.profile_check (subBounds_contains hx (pointBounds_contains 1))
  have hz:=Exact.Interval.sqrt hf.price_check (subBounds_contains
    (pointBounds_contains ((1+2*d.eta)^2)) (scaleBounds_contains hx ((2*d.eta)^2)))
  constructor
  · simpa only [profileRadicand,Energy.SupportCapacity.profileRoot,sub_zero,Rat.cast_one,one_pow] using hp
  · simpa only [priceRadicand,Energy.SupportCapacity.priceRoot,sub_zero,Rat.cast_pow,Rat.cast_add,
      Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,mul_comm] using hz

theorem phaseSlope_sound {d : Certificate} (h : check d=true) :
    Contains (phaseSlope d) (DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst (radialT U d.anchor/2) d.phase) := by
  have hf:=check_facts h
  have ht:=trig_sound h
  have hx:=radius_sound h
  have hprod:=mulBounds_contains hx ht.2.2.2.1
  have hd:=addBounds_contains (subBounds_contains
    (nonnegativePowBounds_contains (by linarith [hf.radius_one] : 0≤(radius d).lo) hx 2)
    (scaleBounds_contains hprod 2)) (pointBounds_contains 1)
  have hh:=mulBounds_contains (subBounds_contains hprod (pointBounds_contains 1))
    (positiveInvBounds_contains hf.phaseDen_pos hd)
  simpa [phaseSlope,DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst,Eden,phaseDen,
    div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh

theorem negativeSlope_sound {d : Certificate} (h : check d=true) :
    Contains (negativeSlope d) (-DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first d.eta d.anchor) := by
  have hf:=check_facts h
  have ht:=trig_sound h
  have hr:=radial_sound h
  have hx:=radius_sound h
  have hw:=roots_sound h
  have hd:=mulBounds_contains hr.2 hw.1
  have hn:=mulBounds_contains hw.2 ht.1
  have hh:=mulBounds_contains hn (positiveInvBounds_contains hf.slopeDen_pos hd)
  have hroot : 0<radialRoot U d.anchor :=
    (show (0 : ℝ)<d.root.lo by exact_mod_cast hf.root_pos).trans_le hr.2.1
  have hR : 1<radialT U d.anchor/2 :=
    (show (1 : ℝ)<(radius d).lo by exact_mod_cast hf.radius_one).trans_le hx.1
  have hp:=profileRoot_pos (j:=0) (c:=1) (T:=radialT U d.anchor/2)
    (by norm_num) (by simpa using hR)
  have hid : Energy.SupportCapacity.priceRoot 0 ((1+2*(d.eta : ℝ))^2) (2*d.eta)
      (radialT U d.anchor/2)*Real.sin (Real.pi*(d.anchor : ℝ))*
      (radialRoot U d.anchor*Energy.SupportCapacity.profileRoot 0 1 (radialT U d.anchor/2))⁻¹=
      -DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first d.eta d.anchor := by
    unfold DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first DiskCovering.N23.Lower.Geometry.NNEnvelope.HFirst DiskCovering.N23.Lower.Geometry.NNEnvelope.first
      pricedFirst profileFirst radialFirst
    simp only [sub_zero]
    field_simp [Real.pi_ne_zero,hroot.ne',hp.ne',show radialT U d.anchor≠0 by linarith]
  exact hid ▸ hh

theorem value_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.NNEnvelope.angular (radialT U d.anchor/2) d.phase≤(d.value : ℝ) := by
  have hf:=check_facts h
  have ht:=trig_sound h
  have hx:=radius_sound h
  have hv0 : (0 : ℝ)≤d.value := by exact_mod_cast hf.value_nonneg
  have hv1 : (d.value : ℝ)<1/2 :=
    (by exact_mod_cast hf.value_lt : (d.value : ℝ)<((1/2 : ℚ) : ℝ)).trans_eq (by norm_num)
  have hs0 : (0 : ℝ)≤d.sinPhase.lo := by exact_mod_cast hf.sinPhase_nonneg
  have hsv : (0 : ℝ)≤d.sinValue.lo := by exact_mod_cast hf.sinValue_nonneg
  have hcv : (0 : ℝ)<d.cosValue.lo := by exact_mod_cast hf.cosValue_pos
  have hsin0:=hsv.trans ht.2.2.2.2.1.1
  have hcos0:=hcv.trans_le ht.2.2.2.2.2.1
  have hval : (d.sinPhase.hi : ℝ)*(d.cosValue.hi : ℝ)≤
      (d.sinValue.lo : ℝ)*((radius d).lo-(d.cosPhase.hi : ℝ)) := by exact_mod_cast hf.value_gate
  have hq : (0 : ℝ)<(radius d).lo-(d.cosPhase.hi : ℝ) := by exact_mod_cast hf.quotient_pos
  have harg : Real.sin (Real.pi*(d.phase : ℝ))/
      (radialT U d.anchor/2-Real.cos (Real.pi*(d.phase : ℝ)))≤Real.tan (Real.pi*(d.value : ℝ)) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_div_iff₀ (hq.trans_le (sub_le_sub hx.1 ht.2.2.2.1.2)) hcos0).mpr
    have hl:=mul_le_mul ht.2.2.1.2 ht.2.2.2.2.2.2
      hcos0.le ((hs0.trans ht.2.2.1.1).trans ht.2.2.1.2)
    have hr:=mul_le_mul ht.2.2.2.2.1.1 (sub_le_sub hx.1 ht.2.2.2.1.2) hq.le hsin0
    exact hl.trans (hval.trans hr)
  have hh:=Real.arctan_mono harg
  rw [Real.arctan_tan (by nlinarith [Real.pi_pos] : -(Real.pi/2)<Real.pi*(d.value : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(d.value : ℝ)<Real.pi/2)] at hh
  change Real.arctan _/Real.pi≤_
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [hh])

theorem envelope_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value d.eta d.anchor≤(d.bound : ℝ) := by
  have hf:=check_facts h
  have ha:=anchor_mem h
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩
  have hp:=(DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.price_bounds hb.2.2.1 (by linarith [hb.2.1]) (eta_mem h)).2
  have hR : 1<radialT U d.anchor/2 := by linarith [hb.2.2.1]
  have hlam : 0≤2*(d.eta : ℝ) := by linarith [(eta_mem h).1]
  have hlocal : 2*(d.eta : ℝ)*(radialT U d.anchor/2-1)≤1 := by nlinarith only [hp]
  have hu:=DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer_mem hR hlam hlocal
  have hu₀ : (d.phase : ℝ)∈Set.Icc (0 : ℝ) (1/2) :=
    ⟨by exact_mod_cast hf.phase_nonneg,
      (by exact_mod_cast hf.phase_le : (d.phase : ℝ)≤((1/2 : ℚ) : ℝ)).trans_eq (by norm_num)⟩
  have ht:=DiskCovering.N23.Lower.Geometry.NNEnvelope.angular_le_tangent hR hu₀ hu
  have hs:=subBounds_contains (phaseSlope_sound h) (pointBounds_contains (2*d.eta))
  have hr : Contains ⟨-d.phase,1/2-d.phase⟩
      (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer (2*d.eta) (radialT U d.anchor/2)-(d.phase : ℝ)) := by
    constructor <;> push_cast <;> linarith [hu.1,hu.2]
  have hm:=(mulBounds_contains hs hr).2
  have hv:=value_upper h
  have hg : (d.value : ℝ)-2*(d.eta : ℝ)*(d.phase : ℝ)+((phaseError d).hi : ℝ)≤d.bound := by
    exact_mod_cast hf.envelope_gate
  change (DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst (radialT U d.anchor/2) d.phase-((2*d.eta : ℚ) : ℝ))*
    (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer (2*d.eta) (radialT U d.anchor/2)-(d.phase : ℝ))≤
      ((phaseError d).hi : ℝ) at hm
  push_cast at hm
  have hcomb : (DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst (radialT U d.anchor/2) d.phase-2*(d.eta : ℝ))*
      (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer (2*d.eta) (radialT U d.anchor/2)-(d.phase : ℝ)) =
      DiskCovering.N23.Lower.Geometry.NNEnvelope.angularFirst (radialT U d.anchor/2) d.phase*
        (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer (2*d.eta) (radialT U d.anchor/2)-(d.phase : ℝ))-
      2*(d.eta : ℝ)*DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer (2*d.eta) (radialT U d.anchor/2)+
      2*(d.eta : ℝ)*(d.phase : ℝ) := by ring
  rw [hcomb] at hm
  change DiskCovering.N23.Lower.Geometry.NNEnvelope.angular (radialT U d.anchor/2)
      (DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer (2*d.eta) (radialT U d.anchor/2))-
      2*(d.eta : ℝ)*DiskCovering.N23.Lower.Geometry.NNEnvelope.optimizer (2*d.eta) (radialT U d.anchor/2)≤_
  linarith only [ht,hm,hv,hg]

theorem slope_bounds {d : Certificate} (h : check d=true) :
    -1≤DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first d.eta d.anchor ∧
      DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first d.eta d.anchor≤-24/25 := by
  have hf:=check_facts h
  have hd:=negativeSlope_sound h
  have hlo : (24/25 : ℝ)≤(negativeSlope d).lo :=
    (by norm_num : (24/25 : ℝ)=((24/25 : ℚ) : ℝ)).trans_le (by exact_mod_cast hf.slope_lower)
  have hhi : ((negativeSlope d).hi : ℝ)≤1 := by exact_mod_cast hf.slope_upper
  constructor <;> linarith [hd.1,hd.2]

theorem sound {d : Certificate} (h : check d=true) (hA : maxArc U≤(gapCap : ℝ))
    {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value d.eta a≤
      (d.bound : ℝ)+(d.anchor : ℝ)+((gapCap : ℝ)-d.anchor)/25-a := by
  have hs:=slope_bounds h
  have hh:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.common_slope_bound (eta_mem h) (anchor_mem h) ha hA
    (envelope_upper h) hs.1 (by linarith [hs.2]) (by norm_num : (0 : ℝ)≤1/25)
  convert hh using 1; ring

end
end DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate
