module

public import DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate
public import DiskCovering.N23.Lower.Geometry.NNZeroArcPrice

@[expose] public section

/-! Three full-domain NN prices at eta=1/8. The original two phases are
charged through the proven merged phase with coefficient 2 eta. Only the
old 1/16 and 1/32 arc anchors and the fixed radius 3/2 are used. Ordinary
NN needs just the existing concave tangent; endpoint NN uses the existing
3/2 strong-concavity theorem. No new analytic premise is supplied.
-/
namespace DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate
open Root (U U_lt_third gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval

def etaQ : ℚ := 1/8
def anchorQ : ℚ := 1/32
def pointUpper : ℚ := 236192/1000000
def slopeBound : ℚ := 3/250
def ordinaryUpper : ℚ := 43/200
def endpointUpper : ℚ := 2363/10000
def zeroUpper : ℚ := 7/40

structure Certificate where
  ordinary : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate
  endpoint : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate
  small : Energy.SupportCapacity.TangentCertificate.Certificate
  zero : DiskCovering.N23.Lower.Geometry.NNZeroArcData.Certificate
  deriving DecidableEq,Repr

def arcError (d : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds 1)
    (DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate.negativeSlope d.ordinary))
    ⟨-d.ordinary.anchor,gapCap-d.ordinary.anchor⟩

def jointSlope (d : Certificate) : Bounds :=
  subBounds (subBounds (pointBounds (1/2))
    (DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate.negativeSlope d.endpoint))
    (scaleBounds (Energy.SupportCapacity.TangentCertificate.negativeSlope upperRadiusQ d.small) (1/2))

def Facts (d : Certificate) : Prop :=
  d.ordinary.eta=etaQ ∧ d.ordinary.anchor=1/16 ∧
  d.ordinary.bound+d.ordinary.anchor+(arcError d).hi≤ordinaryUpper ∧
  d.endpoint.eta=etaQ ∧ d.endpoint.anchor=anchorQ ∧
  d.small.kind=.D ∧ d.small.anchor=d.endpoint.anchor ∧
  d.endpoint.bound+d.endpoint.anchor/2+d.small.value/2≤pointUpper ∧
  -slopeBound≤(jointSlope d).lo ∧ (jointSlope d).hi≤slopeBound ∧
  d.zero.radius=3/2 ∧ d.zero.price=2*etaQ ∧ d.zero.bound=zeroUpper

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.ordinary &&
    DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.endpoint &&
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.small &&
    DiskCovering.N23.Lower.Geometry.NNZeroArcPrice.check d.zero && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.ordinary=true ∧
    DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.endpoint=true ∧
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.small=true ∧
    DiskCovering.N23.Lower.Geometry.NNZeroArcPrice.check d.zero=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

theorem peak_arithmetic : pointUpper+slopeBound^2/3≤endpointUpper := by
  norm_num [pointUpper,slopeBound,endpointUpper]

noncomputable section

theorem ordinary_envelope {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value (etaQ : ℝ) a+a≤(ordinaryUpper : ℝ) := by
  obtain ⟨hO,hH,hD,hZ,heta,ha0,hgate,hrest⟩:=check_parts h
  have ht:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value_le_tangent
    (DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.eta_mem hO)
    (DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.anchor_mem hO) ha
  have hv:=DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.envelope_upper hO
  have hs:=subBounds_contains (pointBounds_contains (1 : ℚ))
    (DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.negativeSlope_sound hO)
  have hr : Contains ⟨-d.ordinary.anchor,gapCap-d.ordinary.anchor⟩
      (a-(d.ordinary.anchor : ℝ)) := by
    constructor <;> push_cast <;>
      linarith [ha.1,ha.2,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap]
  have hm:=(mulBounds_contains hs hr).2
  rw [Rat.cast_one] at hm
  change ((1 : ℝ)- -DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first d.ordinary.eta d.ordinary.anchor)*
    (a-(d.ordinary.anchor : ℝ))≤((arcError d).hi : ℝ) at hm
  have hg : (d.ordinary.bound : ℝ)+(d.ordinary.anchor : ℝ)+
      ((arcError d).hi : ℝ)≤(ordinaryUpper : ℝ) := by exact_mod_cast hgate
  rw [heta] at ht hv hm
  nlinarith only [ht,hv,hm,hg]

theorem ordinary_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*(etaQ : ℝ)*u+a≤(ordinaryUpper : ℝ) := by
  have hm:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.maximum ha
    (show (etaQ : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num [etaQ]) hu
  have hp:=ordinary_envelope h ha
  linarith only [hm,hp]

theorem anchor_mem {d : Certificate} (h : check d=true) :
    (anchorQ : ℝ)∈Set.Ico 0 (maxArc U) := by
  obtain ⟨hO,hH,hD,hZ,hetaO,haO,hgate,heta,ha,hrest⟩:=check_parts h
  simpa only [ha] using DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.anchor_mem hH

theorem point_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedValue (etaQ : ℝ) anchorQ≤(pointUpper : ℝ) := by
  obtain ⟨hO,hH,hD,hZ,hetaO,haO,hgate,heta,ha,hkind,haD,hvalue,hlo,hhi,hrest⟩:=check_parts h
  have hh:=DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.envelope_upper hH
  have hd:=Energy.SupportCapacity.TangentCertificate.value_upper_checked hD
  have hv : (d.endpoint.bound : ℝ)+(d.endpoint.anchor : ℝ)/2+
      (d.small.value : ℝ)/2≤(pointUpper : ℝ) := by exact_mod_cast hvalue
  rw [heta,ha] at hh
  rw [hkind,haD,ha] at hd
  rw [ha] at hv
  change basicCapacity .D U anchorQ≤(d.small.value : ℝ) at hd
  unfold DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedValue
  linarith only [hh,hd,hv]

theorem jointSlope_contains {d : Certificate} (h : check d=true) :
    Contains (jointSlope d)
      (DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ) := by
  obtain ⟨hO,hH,hD,hZ,hetaO,haO,hgate,heta,ha,hkind,haD,hvalue,hlo,hhi,hrest⟩:=check_parts h
  have hh : Contains (DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate.negativeSlope d.endpoint)
      (-DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first etaQ anchorQ) := by
    simpa only [heta,ha] using DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.negativeSlope_sound hH
  have hd : Contains (Energy.SupportCapacity.TangentCertificate.negativeSlope upperRadiusQ d.small)
      (-basicFirst .D U anchorQ) := by
    have hk : Energy.SupportCapacity.ThirdRadius.Admissible d.small.kind := by rw [hkind];simp [Energy.SupportCapacity.ThirdRadius.Admissible]
    have hp:=Energy.SupportCapacity.TangentCertificate.negativeSlope_contains_third hD
      (show (upperRadiusQ : ℝ)<1/3 from U_lt_third) hk
    simpa only [hkind,haD,ha] using! hp
  have hs:=subBounds_contains (subBounds_contains (pointBounds_contains (1/2 : ℚ)) hh)
    (scaleBounds_contains hd (1/2 : ℚ))
  have hid : (((1/2 : ℚ) : ℝ)- -DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.first etaQ anchorQ)-
      (-basicFirst .D U anchorQ)*((1/2 : ℚ) : ℝ)=
      DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ := by
    unfold DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedFirst
    push_cast
    ring
  rw [hid] at hs
  exact hs

theorem slope_bounds {d : Certificate} (h : check d=true) :
    -(slopeBound : ℝ)≤DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ ∧
      DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ≤(slopeBound : ℝ) := by
  obtain ⟨hO,hH,hD,hZ,hetaO,haO,hgate,heta,ha,hkind,haD,hvalue,hlo,hhi,hrest⟩:=check_parts h
  have hs:=jointSlope_contains h
  have hl : -(slopeBound : ℝ)≤(jointSlope d).lo := by exact_mod_cast hlo
  have hu : ((jointSlope d).hi : ℝ)≤(slopeBound : ℝ) := by exact_mod_cast hhi
  exact ⟨hl.trans hs.1,hs.2.trans hu⟩

theorem endpoint_envelope {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedValue (etaQ : ℝ) a≤(endpointUpper : ℝ) := by
  have hp:=DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeated_le_peak
    (show (etaQ : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num [etaQ]) (anchor_mem h) ha
  have hv:=point_upper h
  have hs:=slope_bounds h
  have hm:=mul_nonneg
    (show 0≤(slopeBound : ℝ)-DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ by
      linarith only [hs.2])
    (show 0≤(slopeBound : ℝ)+DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ by
      linarith only [hs.1])
  have hb : (pointUpper : ℝ)+(slopeBound : ℝ)^2/3≤(endpointUpper : ℝ) := by
    exact_mod_cast peak_arithmetic
  nlinarith only [hp,hv,hs.1,hs.2,hm,hb]

theorem endpoint_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*(etaQ : ℝ)*u+a/2+
      Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi)≤(endpointUpper : ℝ) := by
  have hm:=DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.repeated_maximum
    (eta:=(etaQ : ℝ)) (by norm_num [etaQ]) ha hu
  exact hm.trans (endpoint_envelope h ha)

theorem zero_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*(etaQ : ℝ)*u≤(zeroUpper : ℝ) := by
  obtain ⟨hO,hH,hD,hZ,hetaO,haO,hgate,heta,haH,hkind,haD,hvalue,hlo,hhi,
    hrad,hprice,hbound⟩:=check_parts h
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hm:=DiskCovering.N23.Lower.Geometry.NNZeroArcPrice.angular_antitone_radius
    (R₀:=3/2) (R:=radialT U a/2) (by norm_num) (by linarith) hu
  have hp:=DiskCovering.N23.Lower.Geometry.NNZeroArcPrice.certificate_sound hZ hu
  rw [hrad,hprice,hbound] at hp
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,DiskCovering.N23.Lower.Geometry.NNEnvelope.angular] at hp
  linarith only [hm,hp]

end
end DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceCertificate
