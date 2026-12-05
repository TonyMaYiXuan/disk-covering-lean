module

public import DiskCovering.N23.Lower.Geometry.CapEndpointStrongEnvelope
public import DiskCovering.N23.Lower.Geometry.CapEndpointPriceInput
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate

@[expose] public section

/-! The new input is only the NN jet at the already prescribed 1/32.
Its derivative interval concerns NN+a/2+D/2, with twice the original
phase price inside NN. The ordinary jet is the existing checked input.
Both are extended by the same proved 3/2 curvature; no common-arc or
stationary-phase premise is added to either physical endpoint. -/
namespace DiskCovering.N23.Geometry.CapEndpointStrongPriceCertificate

open SupportCapacity DiskCovering.Interval

def etaQ : ℚ:=23/100
def anchorQ : ℚ:=1/32
def pointUpper : ℚ:=1972/10000
def slopeBound : ℚ:=9/200
def normalUpper : ℚ:=164439/1000000+(7/250)^2/3
def repeatedUpper : ℚ:=pointUpper+slopeBound^2/3
def mixedThreshold : ℚ:=9073483567/25000000000

structure Certificate where
  repeated : RepeatedNormalPointCertificate.Certificate
  small : TangentCertificate.Certificate
  deriving DecidableEq,Repr

def jointSlope (d : Certificate) : Bounds:=
  subBounds (subBounds (pointBounds (1/2))
    (RepeatedNormalPriceCertificate.negativeSlope d.repeated))
    (scaleBounds (TangentCertificate.negativeSlope upperRadiusQ d.small) (1/2))

def Facts (d : Certificate) : Prop:=
  d.repeated.eta=etaQ ∧ d.repeated.anchor=anchorQ ∧
  d.small.kind=.D ∧ d.small.anchor=d.repeated.anchor ∧
  d.repeated.bound+d.repeated.anchor/2+d.small.value/2≤pointUpper ∧
  -slopeBound≤(jointSlope d).lo ∧ (jointSlope d).hi≤slopeBound

instance (d : Certificate) : Decidable (Facts d):=by unfold Facts;infer_instance

def check (d : Certificate) : Bool:=
  RepeatedNormalPointCertificate.check d.repeated &&
    TangentCertificate.check upperRadiusQ gapCap d.small && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    RepeatedNormalPointCertificate.check d.repeated=true ∧
      TangentCertificate.check upperRadiusQ gapCap d.small=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

theorem budget_checked : normalUpper+repeatedUpper<mixedThreshold := by
  norm_num [normalUpper,repeatedUpper,pointUpper,slopeBound,mixedThreshold]

theorem budget_value : normalUpper+repeatedUpper=543863/1500000 := by
  norm_num [normalUpper,repeatedUpper,pointUpper,slopeBound]

noncomputable section

theorem anchor_mem {d : Certificate} (h : check d=true) :
    (anchorQ : ℝ)∈Set.Ico 0 (maxArc U) := by
  obtain ⟨hH,hD,hf⟩:=check_parts h
  simpa only [hf.2.1] using RepeatedNormalPointCertificate.anchor_mem hH

theorem point_upper {d : Certificate} (h : check d=true) :
    CapEndpointStrongEnvelope.repeatedValue (etaQ : ℝ) anchorQ≤(pointUpper : ℝ) := by
  obtain ⟨hH,hD,heta,ha,hkind,haD,hvalue,hlo,hhi⟩:=check_parts h
  have hh:=RepeatedNormalPointCertificate.envelope_upper hH
  have hd:=TangentCertificate.value_upper_checked hD
  have hv : (d.repeated.bound : ℝ)+(d.repeated.anchor : ℝ)/2+
      (d.small.value : ℝ)/2≤(pointUpper : ℝ) := by exact_mod_cast hvalue
  rw [heta,ha] at hh
  rw [hkind,haD,ha] at hd
  rw [ha] at hv
  change basicCapacity .D U anchorQ≤(d.small.value : ℝ) at hd
  unfold CapEndpointStrongEnvelope.repeatedValue
  linarith only [hh,hd,hv]

theorem jointSlope_contains {d : Certificate} (h : check d=true) :
    Contains (jointSlope d)
      (CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ) := by
  obtain ⟨hH,hD,heta,ha,hkind,haD,hvalue,hlo,hhi⟩:=check_parts h
  have hh : Contains (RepeatedNormalPriceCertificate.negativeSlope d.repeated)
      (-RepeatedNormalEnvelope.first etaQ anchorQ) := by
    simpa only [heta,ha] using RepeatedNormalPointCertificate.negativeSlope_sound hH
  have hd : Contains (TangentCertificate.negativeSlope upperRadiusQ d.small)
      (-basicFirst .D U anchorQ) := by
    have hk : ThirdRadius.Admissible d.small.kind:=by rw [hkind];simp [ThirdRadius.Admissible]
    have hp:=TangentCertificate.negativeSlope_contains_third hD
      (show (upperRadiusQ : ℝ)<1/3 from U_lt_third) hk
    simpa only [hkind,haD,ha] using! hp
  have hs:=subBounds_contains (subBounds_contains (pointBounds_contains (1/2 : ℚ)) hh)
    (scaleBounds_contains hd (1/2 : ℚ))
  have hid : (((1/2 : ℚ) : ℝ)- -RepeatedNormalEnvelope.first etaQ anchorQ)-
      (-basicFirst .D U anchorQ)*((1/2 : ℚ) : ℝ)=
      CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ := by
    unfold CapEndpointStrongEnvelope.repeatedFirst
    push_cast
    ring
  rw [hid] at hs
  exact hs

theorem slope_bounds {d : Certificate} (h : check d=true) :
    -(slopeBound : ℝ)≤CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ ∧
      CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ≤(slopeBound : ℝ) := by
  obtain ⟨hH,hD,heta,ha,hkind,haD,hvalue,hlo,hhi⟩:=check_parts h
  have hs:=jointSlope_contains h
  have hl : -(slopeBound : ℝ)≤(jointSlope d).lo:=by exact_mod_cast hlo
  have hu : ((jointSlope d).hi : ℝ)≤(slopeBound : ℝ):=by exact_mod_cast hhi
  exact ⟨hl.trans hs.1,hs.2.trans hu⟩

theorem repeated_envelope_bound {d : Certificate} (h : check d=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    CapEndpointStrongEnvelope.repeatedValue (etaQ : ℝ) a≤(repeatedUpper : ℝ) := by
  have hp:=CapEndpointStrongEnvelope.repeated_le_peak
    (show (etaQ : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num [etaQ]) (anchor_mem h) ha
  have hv:=point_upper h
  have hs:=slope_bounds h
  have hm:=mul_nonneg
    (show 0≤(slopeBound : ℝ)-CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ by
      linarith only [hs.2])
    (show 0≤(slopeBound : ℝ)+CapEndpointStrongEnvelope.repeatedFirst (etaQ : ℝ) anchorQ by
      linarith only [hs.1])
  have he : (repeatedUpper : ℝ)=(pointUpper : ℝ)+(slopeBound : ℝ)^2/3 := by
    simp only [repeatedUpper,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  rw [he]
  nlinarith only [hp,hv,hm]

theorem normal_envelope_bound {a : ℝ} (ha : a∈physicalDomain U) :
    CapEndpointEnvelope.value (23/100 : ℝ) a≤(normalUpper : ℝ) := by
  have ha₀ : (1/32 : ℝ)∈Set.Ico 0 (maxArc U) := by
    simpa only [CapEndpointPriceCertificate.anchorQ,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using!
      CapEndpointPriceCertificate.anchor_mem CapEndpointPriceInput.checked
  have hp:=CapEndpointStrongEnvelope.normal_le_peak
    (show (23/100 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) ha₀ ha
  have hv:=CapEndpointPriceInput.point_upper
  have hs:=CapEndpointPriceInput.slope_bounds
  have hm:=mul_nonneg
    (show 0≤(7/250 : ℝ)-CapEndpointEnvelope.first (23/100 : ℝ) (1/32) by
      linarith only [hs.2])
    (show 0≤(7/250 : ℝ)+CapEndpointEnvelope.first (23/100 : ℝ) (1/32) by
      linarith only [hs.1])
  have he : (normalUpper : ℝ)=(164439/1000000 : ℝ)+(7/250)^2/3 := by
    norm_num only [normalUpper,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  rw [he]
  nlinarith only [hp,hv,hm]

end
end DiskCovering.N23.Geometry.CapEndpointStrongPriceCertificate
