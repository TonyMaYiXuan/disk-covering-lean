module

public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! One prescribed joint tangent, at a=1/32 and eta=23/100.
The input consists of the existing E and D point certificates. Their
independently checked values and derivatives are added before extending
the joint tangent. No separate maximization of the cap endpoint term is
used, and no numerical stationary-point equality is assumed.
-/
namespace DiskCovering.N23.Lower.Geometry.CapEndpointPriceCertificate
open Root (U U_lt_third gapCap upperRadiusQ)

open Energy.SupportCapacity Exact.Interval

def etaQ : ℚ:=23/100
def anchorQ : ℚ:=1/32
def pointUpper : ℚ:=164439/1000000
def slopeUpper : ℚ:=7/250

structure Certificate where
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  small : Energy.SupportCapacity.TangentCertificate.Certificate
  deriving DecidableEq,Repr

def jointSlope (d : Certificate) : Bounds :=
  subBounds (subBounds (pointBounds (1/2)) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal))
    (scaleBounds (Energy.SupportCapacity.TangentCertificate.negativeSlope upperRadiusQ d.small) (1/2))

def Facts (d : Certificate) : Prop :=
  d.normal.kind=.E ∧ d.normal.eta=etaQ ∧ d.normal.anchor=anchorQ ∧
  d.small.kind=.D ∧ d.small.anchor=d.normal.anchor ∧
  d.normal.value-d.normal.eta*d.normal.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi+
    d.normal.anchor/2+d.small.value/2≤pointUpper ∧
  0≤(jointSlope d).lo ∧ (jointSlope d).hi≤slopeUpper

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal && Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.small &&
    decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal=true ∧
      Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap d.small=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

theorem budget_checked :
    pointUpper+slopeUpper*(gapCap-anchorQ)<1/6 := by
  norm_num [pointUpper,slopeUpper,gapCap,anchorQ]

noncomputable section

theorem anchor_mem {d : Certificate} (h : check d=true) :
    (anchorQ : ℝ)∈Set.Ico 0 (maxArc U) := by
  obtain ⟨hE,hD,hf⟩:=check_parts h
  simpa only [hf.2.2.1] using DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hE

theorem point_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value (etaQ : ℝ) anchorQ≤(pointUpper : ℝ) := by
  obtain ⟨hE,hD,hkE,heta,ha,hkD,haD,hvalue,hlo,hhi⟩:=check_parts h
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
  obtain ⟨hE,hD,hkE,heta,ha,hkD,haD,hvalue,hlo,hhi⟩:=check_parts h
  have he : Contains (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal)
      (-envelopeFirst .E U etaQ anchorQ) := by
    simpa only [hkE,heta,ha] using DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hE
  have hd : Contains (Energy.SupportCapacity.TangentCertificate.negativeSlope upperRadiusQ d.small)
      (-basicFirst .D U anchorQ) := by
    have hkind : Energy.SupportCapacity.ThirdRadius.Admissible d.small.kind:=by rw [hkD];simp [Energy.SupportCapacity.ThirdRadius.Admissible]
    have hsmall:=Energy.SupportCapacity.TangentCertificate.negativeSlope_contains_third hD
      (show (upperRadiusQ : ℝ)<1/3 from U_lt_third) hkind
    simpa only [hkD, haD, ha, U] using hsmall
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
  obtain ⟨hE,hD,hkE,heta,ha,hkD,haD,hvalue,hlo,hhi⟩:=check_parts h
  have hs:=jointSlope_contains h
  have hl : (0 : ℝ)≤(jointSlope d).lo:=by exact_mod_cast hlo
  have hu : ((jointSlope d).hi : ℝ)≤(slopeUpper : ℝ):=by exact_mod_cast hhi
  exact ⟨hl.trans hs.1,hs.2.trans hu⟩

/-- The positive checked tangent slope is bounded on the same entire
physical interval. No extra maxArc or exact-optimizer premise remains. -/
theorem sound {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) : DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value (etaQ : ℝ) a<1/6 := by
  have ht:=DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.value_le_tangent
    (show (etaQ : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num [etaQ]) (anchor_mem h) ha
  have hv:=point_upper h
  have hs:=slope_bounds h
  have haA : a≤(gapCap : ℝ):=ha.2.trans DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap
  have hm₁:=mul_le_mul_of_nonneg_left
    (sub_le_sub_right haA (anchorQ : ℝ)) hs.1
  have hm₂:=mul_le_mul_of_nonneg_right hs.2
    (show 0≤(gapCap : ℝ)-(anchorQ : ℝ) by norm_num [gapCap,anchorQ])
  have hb : (pointUpper : ℝ)+(slopeUpper : ℝ)*((gapCap : ℝ)-(anchorQ : ℝ))<1/6 := by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 budget_checked
  linarith only [ht,hv,hm₁,hm₂,hb]

end
end DiskCovering.N23.Lower.Geometry.CapEndpointPriceCertificate
