module

public import DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! Fixed prices for seven ordinary root faces.  The old eight-face
phase price is not reused: eta is exactly 1/8.  The endpoint uses the
existing full-domain strong concavity and one fixed 1/32 point jet.
Ordinary and zero-arc prices use the existing complete-domain checker.
All continuous soundness is logical; the certificate has rational fields
only.  No optimizer or finite phase sampling is asserted as a hypothesis.
-/
namespace DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate
open Root (U U_lt_third gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval

def etaQ : ℚ := 1/8
def anchorQ : ℚ := 1/32
def pointUpper : ℚ := 191449/1000000
def slopeUpper : ℚ := 21/500
def endpointUpper : ℚ := 4801/25000
def ordinaryUpper : ℚ := 831/5000
def zeroUpper : ℚ := 13/100

structure Certificate where
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  small : Energy.SupportCapacity.TangentCertificate.Certificate
  ordinary : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  zero : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  deriving DecidableEq,Repr

def jointSlope (d : Certificate) : Bounds :=
  subBounds (subBounds (pointBounds (1/2)) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal))
    (scaleBounds (Energy.SupportCapacity.TangentCertificate.negativeSlope upperRadiusQ d.small) (1/2))

def Facts (d : Certificate) : Prop :=
  d.normal.kind=.E ∧ d.normal.eta=etaQ ∧ d.normal.anchor=anchorQ ∧
  d.small.kind=.D ∧ d.small.anchor=d.normal.anchor ∧
  d.normal.value-d.normal.eta*d.normal.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi+
    d.normal.anchor/2+d.small.value/2≤pointUpper ∧
  0≤(jointSlope d).lo ∧ (jointSlope d).hi≤slopeUpper ∧
  d.ordinary.kind=.E ∧ d.ordinary.eta=etaQ ∧ d.ordinary.price=1 ∧
    d.ordinary.intercept=ordinaryUpper ∧
  d.zero.kind=.E ∧ d.zero.eta=etaQ ∧ d.zero.price=0 ∧ d.zero.intercept=zeroUpper

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal &&
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.small &&
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.zero && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal=true ∧
      Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.small=true ∧
      DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary=true ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.zero=true ∧
      Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

theorem peak_arithmetic : pointUpper+slopeUpper^2/3≤endpointUpper := by
  norm_num [pointUpper,slopeUpper,endpointUpper]

noncomputable section

theorem anchor_mem {d : Certificate} (h : check d=true) :
    (anchorQ : ℝ)∈Set.Ico 0 (maxArc U) := by
  obtain ⟨hE,hD,hO,hZ,hf⟩:=check_parts h
  simpa only [hf.2.2.1] using DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hE

theorem point_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value (etaQ : ℝ) anchorQ≤(pointUpper : ℝ) := by
  obtain ⟨hE,hD,hO,hZ,hkE,heta,ha,hkD,haD,hvalue,hlo,hhi,ho⟩:=check_parts h
  have he:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper hE
  have hd:=Energy.SupportCapacity.TangentCertificate.value_upper_checked hD
  have hp : (d.normal.value : ℝ)-(d.normal.eta : ℝ)*(d.normal.phase : ℝ)+
      ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi : ℝ)+(d.normal.anchor : ℝ)/2+
      (d.small.value : ℝ)/2≤(pointUpper : ℝ) := by exact_mod_cast hvalue
  rw [hkE,heta,ha] at he
  rw [hkD,haD,ha] at hd
  rw [heta,ha] at hp
  change basicCapacity .D U anchorQ≤(d.small.value : ℝ) at hd
  unfold DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value
  linarith only [he,hd,hp]

theorem jointSlope_contains {d : Certificate} (h : check d=true) :
    Contains (jointSlope d) (DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.first (etaQ : ℝ) anchorQ) := by
  obtain ⟨hE,hD,hO,hZ,hkE,heta,ha,hkD,haD,hvalue,hlo,hhi,ho⟩:=check_parts h
  have he : Contains (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal)
      (-envelopeFirst .E U etaQ anchorQ) := by
    simpa only [hkE,heta,ha] using DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hE
  have hd : Contains (Energy.SupportCapacity.TangentCertificate.negativeSlope upperRadiusQ d.small)
      (-basicFirst .D U anchorQ) := by
    have hkind : Energy.SupportCapacity.ThirdRadius.Admissible d.small.kind := by rw [hkD];simp [Energy.SupportCapacity.ThirdRadius.Admissible]
    have hsmall:=Energy.SupportCapacity.TangentCertificate.negativeSlope_contains_third hD
      (show (upperRadiusQ : ℝ)<1/3 from U_lt_third) hkind
    simpa only [hkD,haD,ha] using! hsmall
  have hh:=subBounds_contains
    (subBounds_contains (pointBounds_contains (1/2 : ℚ)) he)
    (scaleBounds_contains hd (1/2 : ℚ))
  have hid : (((1/2 : ℚ) : ℝ)- -envelopeFirst .E U etaQ anchorQ)-
      (-basicFirst .D U anchorQ)*((1/2 : ℚ) : ℝ)=
        DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.first (etaQ : ℝ) anchorQ := by
    unfold DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.first
    push_cast
    ring
  rw [hid] at hh
  exact hh

theorem slope_bounds {d : Certificate} (h : check d=true) :
    0≤DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.first (etaQ : ℝ) anchorQ ∧
      DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.first (etaQ : ℝ) anchorQ≤(slopeUpper : ℝ) := by
  obtain ⟨hE,hD,hO,hZ,hkE,heta,ha,hkD,haD,hvalue,hlo,hhi,ho⟩:=check_parts h
  have hs:=jointSlope_contains h
  have hl : (0 : ℝ)≤(jointSlope d).lo := by exact_mod_cast hlo
  have hu : ((jointSlope d).hi : ℝ)≤(slopeUpper : ℝ) := by exact_mod_cast hhi
  exact ⟨hl.trans hs.1,hs.2.trans hu⟩

theorem endpoint_envelope {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value (etaQ : ℝ) a≤(endpointUpper : ℝ) := by
  have heta : (etaQ : ℝ)∈Set.Icc (0 : ℝ) (3/10) := by norm_num [etaQ]
  have hp:=DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope.normal_le_peak heta (anchor_mem h) ha
  have hv:=point_upper h
  have hs:=slope_bounds h
  have hsq := mul_self_le_mul_self hs.1 hs.2
  have hb : (pointUpper : ℝ)+(slopeUpper : ℝ)^2/3≤(endpointUpper : ℝ) := by
    exact_mod_cast peak_arithmetic
  nlinarith only [hp,hv,hsq,hb]

theorem endpoint_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(etaQ : ℝ)*u+a/2+
      Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi)≤(endpointUpper : ℝ) := by
  have hm:=DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maximum
    (eta:=(etaQ : ℝ)) (by norm_num [etaQ]) ha hu
  exact hm.trans (endpoint_envelope h ha)

theorem ordinary_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(etaQ : ℝ)*u+a≤(ordinaryUpper : ℝ) := by
  obtain ⟨hE,hD,hO,hZ,hkE,heta,haE,hkD,haD,hvalue,hlo,hhi,
    hko,heto,hpo,hio,hz⟩:=check_parts h
  have hp:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.sound hO DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha hu
  rw [hko,heto,hpo,hio] at hp
  norm_num only [Rat.cast_one,one_mul] at hp
  change E U a u≤(ordinaryUpper : ℝ)-a+(etaQ : ℝ)*u at hp
  linarith only [hp]

theorem zero_bound {d : Certificate} (h : check d=true) {a u : ℝ}
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-(etaQ : ℝ)*u≤(zeroUpper : ℝ) := by
  obtain ⟨hE,hD,hO,hZ,hkE,heta,haE,hkD,haD,hvalue,hlo,hhi,
    hko,heto,hpo,hio,hkz,hetz,hpz,hiz⟩:=check_parts h
  have hp:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.sound hZ DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha hu
  rw [hkz,hetz,hpz,hiz] at hp
  norm_num only [Rat.cast_zero,zero_mul,sub_zero] at hp
  change E U a u≤(zeroUpper : ℝ)+(etaQ : ℝ)*u at hp
  linarith only [hp]

end
end DiskCovering.N23.Lower.Geometry.SevenWheelPriceCertificate
