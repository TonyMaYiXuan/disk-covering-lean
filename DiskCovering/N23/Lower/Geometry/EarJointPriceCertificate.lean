module

public import DiskCovering.N23.Lower.Geometry.EarJointEnvelope
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! Exact finite acceptance of one common-chord supporting plane. The two
radial inputs are bound to existing trigonometric checks; four square-root
gates and a trial-phase tangent bound the actual attained joint maximum. -/
namespace DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate
open Root (U)
open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.EarJointEnvelope
open Energy.SupportCapacity.TangentCertificate

structure Certificate where
  left : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  right : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  phase : ℚ
  value : ℚ
  sinPhase : Bounds
  cosPhase : Bounds
  sinValue : Bounds
  mean : Bounds
  profileRoot : Bounds
  priceRoot : Bounds
  chordRoot : Bounds
  deriving DecidableEq, Repr

def leftX (d : Certificate) : Bounds := subBounds (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial d.left) (pointBounds 2)
def rightX (d : Certificate) : Bounds := subBounds (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial d.right) (pointBounds 2)
def product (d : Certificate) : Bounds := mulBounds (leftX d) (rightX d)
def profileRadicand (d : Certificate) : Bounds := subBounds (product d) (pointBounds 1)
def priceRadicand (d : Certificate) : Bounds :=
  subBounds (pointBounds 1) (scaleBounds (product d) (d.left.eta^2))
def chordRadicand (d : Certificate) : Bounds :=
  subBounds (product d) (nonnegativePowBounds d.sinPhase 2)
def phaseSlope (d : Certificate) : Bounds := mulBounds d.cosPhase (positiveInvBounds d.chordRoot)
def phaseError (d : Certificate) : Bounds :=
  mulBounds (subBounds (phaseSlope d) (pointBounds d.left.eta)) ⟨-d.phase,1/2-d.phase⟩
def leftDen (d : Certificate) : Bounds :=
  scaleBounds (mulBounds (mulBounds d.profileRoot d.left.root) (leftX d)) 2
def rightDen (d : Certificate) : Bounds :=
  scaleBounds (mulBounds (mulBounds d.profileRoot d.right.root) (rightX d)) 2
def negativeLeft (d : Certificate) : Bounds :=
  mulBounds (mulBounds (mulBounds d.priceRoot d.left.sinAnchor) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial d.left))
    (positiveInvBounds (leftDen d))
def negativeRight (d : Certificate) : Bounds :=
  mulBounds (mulBounds (mulBounds d.priceRoot d.right.sinAnchor) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial d.right))
    (positiveInvBounds (rightDen d))
def upperValue (d : Certificate) : ℚ := d.value-d.left.eta*d.phase+(phaseError d).hi

def Facts (d : Certificate) : Prop :=
  d.left.eta=d.right.eta ∧ 0<d.left.anchor ∧ 0<d.right.anchor ∧
  0≤d.phase ∧ d.phase≤1/2 ∧ 0≤d.value ∧ d.value≤1/2 ∧
  CheckSqrt (product d) d.mean ∧ 1<d.mean.lo ∧ d.mean.hi<2 ∧
  CheckSqrt (profileRadicand d) d.profileRoot ∧
  CheckSqrt (priceRadicand d) d.priceRoot ∧
  0≤d.sinPhase.lo ∧ CheckSqrt (chordRadicand d) d.chordRoot ∧
  0<d.chordRoot.lo ∧ 0<d.profileRoot.lo ∧ 0<(leftDen d).lo ∧ 0<(rightDen d).lo ∧
  0≤d.sinValue.lo ∧ d.sinPhase.hi≤d.mean.lo*d.sinValue.lo

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.left && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.right && decide (Facts d) &&
    checkSinPi d.phase d.sinPhase && checkCosPi d.phase d.cosPhase && checkSinPi d.value d.sinValue

theorem check_facts {d : Certificate} (h : check d = true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.left = true ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.right = true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,of_decide_eq_true h.1.1.1.2⟩

noncomputable section

theorem trig_sound {d : Certificate} (h : check d = true) :
    Contains d.sinPhase (Real.sin (Real.pi*(d.phase : ℝ))) ∧
    Contains d.cosPhase (Real.cos (Real.pi*(d.phase : ℝ))) ∧
    Contains d.sinValue (Real.sin (Real.pi*(d.value : ℝ))) := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkSinPi_sound h.1.1.2,checkCosPi_sound h.1.2,checkSinPi_sound h.2⟩

theorem anchors_mem {d : Certificate} (h : check d = true) :
    (d.left.anchor : ℝ) ∈ Set.Ioo 0 (maxArc U) ∧
    (d.right.anchor : ℝ) ∈ Set.Ioo 0 (maxArc U) := by
  obtain ⟨hl,hr,hη,ha,hb,_⟩ := check_facts h
  exact ⟨⟨by exact_mod_cast ha,(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hl).2⟩,
    ⟨by exact_mod_cast hb,(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hr).2⟩⟩

theorem X_sound {d : Certificate} (h : check d = true) :
    Contains (leftX d) (X d.left.anchor) ∧ Contains (rightX d) (X d.right.anchor) := by
  have hf := check_facts h
  exact ⟨subBounds_contains (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound hf.1).1 (pointBounds_contains 2),
    subBounds_contains (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound hf.2.1).1 (pointBounds_contains 2)⟩

theorem mean_sound {d : Certificate} (h : check d = true) :
    Contains d.mean (meanRadius d.left.anchor d.right.anchor) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hm,_⟩ := check_facts h
  exact Exact.Interval.sqrt hm (mulBounds_contains (X_sound h).1 (X_sound h).2)

theorem roots_sound {d : Certificate} (h : check d = true) :
    Contains d.profileRoot (Energy.SupportCapacity.profileRoot 2 1 (meanRadius d.left.anchor d.right.anchor+2)) ∧
    Contains d.priceRoot (Energy.SupportCapacity.priceRoot 2 1 d.left.eta (meanRadius d.left.anchor d.right.anchor+2)) ∧
    Contains d.chordRoot (Jroot (meanRadius d.left.anchor d.right.anchor) (Real.pi*d.phase)) := by
  obtain ⟨hl,hr,hη,ha,hb,hu₀,hu₁,hv₀,hv₁,hm,hm₀,hm₁,hp,hq,hs,hc,_⟩ := check_facts h
  have hx := mulBounds_contains (X_sound h).1 (X_sound h).2
  have haa := anchors_mem h
  have hsq := (mean_bounds ⟨haa.1.1.le,haa.1.2.le⟩ ⟨haa.2.1.le,haa.2.2.le⟩).2.2
  rw [←hsq] at hx
  have hp' := Exact.Interval.sqrt hp (subBounds_contains hx (pointBounds_contains 1))
  have hq' := Exact.Interval.sqrt hq (subBounds_contains (pointBounds_contains 1)
    (scaleBounds_contains hx (d.left.eta^2)))
  have hc' := Exact.Interval.sqrt hc (subBounds_contains hx
    (nonnegativePowBounds_contains hs (trig_sound h).1 2))
  refine ⟨?_,?_,?_⟩
  · simpa only [Energy.SupportCapacity.profileRoot,add_sub_cancel_right,Rat.cast_one,one_pow] using hp'
  · simpa only [Energy.SupportCapacity.priceRoot,add_sub_cancel_right,Rat.cast_one,Rat.cast_pow,mul_comm] using hq'
  · exact hc'

theorem phaseSlope_sound {d : Certificate} (h : check d = true) :
    Contains (phaseSlope d) (angularFirst .J (meanRadius d.left.anchor d.right.anchor+2) d.phase) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := check_facts h
  have hh := mulBounds_contains (trig_sound h).2.1
    (positiveInvBounds_contains hc (roots_sound h).2.2)
  simpa only [phaseSlope,angularFirst,add_sub_cancel_right,div_eq_mul_inv] using hh

private theorem negativeLeft_formula {η a b : ℝ}
    (ha : a ∈ Set.Ioo 0 (maxArc U)) (hb : b ∈ Set.Ioo 0 (maxArc U)) :
    -firstLeft η a b =
      Energy.SupportCapacity.priceRoot 2 1 η (meanRadius a b+2)*Real.sin (Real.pi*a)*radialT U a /
        (2*Energy.SupportCapacity.profileRoot 2 1 (meanRadius a b+2)*radialRoot U a*X a) := by
  obtain ⟨hR,_,_⟩ := mean_bounds ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩
  have hx : X a ≠ 0 := by linarith [(X_bounds ⟨ha.1.le,ha.2.le⟩).1]
  have hroot : radialRoot U a ≠ 0 := (Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ⟨ha.1.le,ha.2⟩)).ne'
  have hprof : Energy.SupportCapacity.profileRoot 2 1 (meanRadius a b+2) ≠ 0 :=
    (profileRoot_pos (by norm_num) (by linarith : 1 < meanRadius a b+2-2)).ne'
  unfold firstLeft hFirst logFirst pricedFirst profileFirst radialFirst
  simp only [add_sub_cancel_right]
  field_simp [Real.pi_ne_zero,hx,hroot,hprof,show meanRadius a b ≠ 0 by linarith]

theorem negativeSlopes_sound {d : Certificate} (h : check d = true) :
    Contains (negativeLeft d) (-firstLeft d.left.eta d.left.anchor d.right.anchor) ∧
    Contains (negativeRight d) (-firstRight d.left.eta d.left.anchor d.right.anchor) := by
  obtain ⟨hl,hr,hη,ha,hb,hu₀,hu₁,hv₀,hv₁,hm,hm₀,hm₁,hp,hq,hs,hc,hc₀,hp₀,hdL,hdR,_⟩ := check_facts h
  have hradL := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound hl
  have hradR := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.radial_sound hr
  have hrt := roots_sound h
  have hdenL := scaleBounds_contains (mulBounds_contains (mulBounds_contains hrt.1 hradL.2) (X_sound h).1) 2
  have hdenR := scaleBounds_contains (mulBounds_contains (mulBounds_contains hrt.1 hradR.2) (X_sound h).2) 2
  have hvL := mulBounds_contains
    (mulBounds_contains (mulBounds_contains hrt.2.1 (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.trig_sound hl).1) hradL.1)
    (positiveInvBounds_contains hdL hdenL)
  have hvR := mulBounds_contains
    (mulBounds_contains (mulBounds_contains hrt.2.1 (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.trig_sound hr).1) hradR.1)
    (positiveInvBounds_contains hdR hdenR)
  have haa := anchors_mem h
  constructor
  · rw [negativeLeft_formula haa.1 haa.2]
    simpa only [negativeLeft,leftDen,Rat.cast_ofNat,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hvL
  · have he : firstRight (d.left.eta : ℝ) d.left.anchor d.right.anchor =
        firstLeft d.left.eta d.right.anchor d.left.anchor := by
      simp only [firstRight,firstLeft,meanRadius,mul_comm]
    rw [he,negativeLeft_formula haa.2 haa.1]
    simpa only [negativeRight,rightDen,Rat.cast_ofNat,div_eq_mul_inv,meanRadius,
      mul_comm,mul_left_comm,mul_assoc] using hvR

theorem value_upper {d : Certificate} (h : check d = true) :
    angularCapacity .J (meanRadius d.left.anchor d.right.anchor+2) d.phase ≤ (d.value : ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,hv₀,hv₁,_,hm₀,_,_,_,_,_,_,_,_,_,hsv,hval⟩ := check_facts h
  have ht := trig_sound h
  have hm := mean_sound h
  have hM : 0 < meanRadius d.left.anchor d.right.anchor := by
    have hc : (1 : ℝ)<d.mean.lo := by exact_mod_cast hm₀
    linarith [hm.1]
  have hsvR : (0 : ℝ)≤d.sinValue.lo := by exact_mod_cast hsv
  have hvalR : (d.sinPhase.hi : ℝ)≤(d.mean.lo : ℝ)*(d.sinValue.lo : ℝ) := by exact_mod_cast hval
  have hprod := mul_le_mul hm.1 ht.2.2.1 hsvR (by linarith : 0 ≤ meanRadius d.left.anchor d.right.anchor)
  have harg : Real.sin (Real.pi*(d.phase : ℝ))/meanRadius d.left.anchor d.right.anchor ≤
      Real.sin (Real.pi*(d.value : ℝ)) := (div_le_iff₀ hM).mpr (by
    nlinarith only [ht.1.2,hvalR,hprod])
  have hh := Real.arcsin_le_arcsin harg
  have hv₀R : (0 : ℝ)≤d.value := by exact_mod_cast hv₀
  have hv₁R : (d.value : ℝ)≤1/2 := by
    have hq : (d.value : ℝ)≤((1/2 : ℚ) : ℝ) := by exact_mod_cast hv₁
    linarith [hq,show ((1/2 : ℚ) : ℝ)=1/2 by norm_num]
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi*(d.value : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(d.value : ℝ)≤Real.pi/2)] at hh
  change Real.arcsin _/Real.pi ≤ _
  exact (div_le_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using hh)

theorem envelope_upper {d : Certificate} (h : check d = true) :
    joint d.left.eta d.left.anchor d.right.anchor ≤ (upperValue d : ℝ) := by
  obtain ⟨hl,hr,hη,ha,hb,hu₀,hu₁,_⟩ := check_facts h
  have haa := anchors_mem h
  have hηD := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem hl
  obtain ⟨hR,hR2,_⟩ := mean_bounds ⟨haa.1.1.le,haa.1.2.le⟩ ⟨haa.2.1.le,haa.2.2.le⟩
  have hT : 3 < meanRadius d.left.anchor d.right.anchor+2 := by linarith
  have hp : (d.left.eta : ℝ)*(meanRadius d.left.anchor d.right.anchor+2-2)≤1 := by
    simpa using (price_bounds hηD hR hR2).2.2.2.le
  have hu := optimizer_mem .J hT hηD.1 hp
  have huD : (d.phase : ℝ)∈Set.Icc (0 : ℝ) (1/2) :=
    ⟨by exact_mod_cast hu₀,by
      have hq : (d.phase : ℝ)≤((1/2 : ℚ) : ℝ) := by exact_mod_cast hu₁
      linarith [hq,show ((1/2 : ℚ) : ℝ)=1/2 by norm_num]⟩
  have ht := angular_le_tangent .J hT huD hu
  have hs := subBounds_contains (phaseSlope_sound h) (pointBounds_contains d.left.eta)
  have hrange : Contains ⟨-d.phase,1/2-d.phase⟩
      (optimizer .J d.left.eta (meanRadius d.left.anchor d.right.anchor+2)-(d.phase : ℝ)) := by
    constructor <;> push_cast <;> linarith [hu.1,hu.2]
  have hm : (angularFirst .J (meanRadius d.left.anchor d.right.anchor+2) d.phase-(d.left.eta : ℝ))*
      (optimizer .J d.left.eta (meanRadius d.left.anchor d.right.anchor+2)-(d.phase : ℝ)) ≤
      ((phaseError d).hi : ℝ) := (mulBounds_contains hs hrange).2
  have hv := value_upper h
  have hcomb :
      angularFirst .J (meanRadius d.left.anchor d.right.anchor+2) d.phase*
        (optimizer .J d.left.eta (meanRadius d.left.anchor d.right.anchor+2)-(d.phase : ℝ))-
      (angularFirst .J (meanRadius d.left.anchor d.right.anchor+2) d.phase-(d.left.eta : ℝ))*
        (optimizer .J d.left.eta (meanRadius d.left.anchor d.right.anchor+2)-(d.phase : ℝ)) =
      (d.left.eta : ℝ)*optimizer .J d.left.eta (meanRadius d.left.anchor d.right.anchor+2)-
        (d.left.eta : ℝ)*(d.phase : ℝ) := by ring
  dsimp only [joint,envelopeProfile,upperValue]
  push_cast
  linarith only [ht,hm,hv,hcomb]

theorem linear_joint {d : Certificate} (h : check d = true) {a b : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U) :
    joint d.left.eta a b ≤ (upperValue d : ℝ)+
      ((negativeLeft d).hi : ℝ)*(d.left.anchor : ℝ)+
      ((negativeRight d).hi : ℝ)*(d.right.anchor : ℝ)-
      ((negativeLeft d).lo : ℝ)*a-((negativeRight d).lo : ℝ)*b := by
  have haa := anchors_mem h
  have ht := joint_le_tangent (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem (check_facts h).1) haa.1 haa.2 ha hb
  have hv := envelope_upper h
  have hs := negativeSlopes_sound h
  have hL₀ := mul_le_mul_of_nonneg_right hs.1.1 ha.1
  have hL₁ := mul_le_mul_of_nonneg_right hs.1.2 haa.1.1.le
  have hR₀ := mul_le_mul_of_nonneg_right hs.2.1 hb.1
  have hR₁ := mul_le_mul_of_nonneg_right hs.2.2 haa.2.1.le
  nlinarith only [ht,hv,hL₀,hL₁,hR₀,hR₁]

end
end DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate
