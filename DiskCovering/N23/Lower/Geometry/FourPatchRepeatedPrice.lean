module

public import DiskCovering.N23.Lower.Geometry.RimPatch169Majorant
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate
public import DiskCovering.N23.Lower.Geometry.R1ClusterZeroEnvelope
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Two ordinary E supports, one genuine H0 support, and two norm
supports pay the complete six-capacity demand after the two original
repeated rim turns are merged.  There are seven original owner arcs.
The paired maxima retain their actual incidences; the two opposite arcs
use their genuine upper bound gapCap to pay a smaller common price.
No independent maximization of the six capacities or arc subdivision.
-/
namespace DiskCovering.N23.Lower.Geometry.FourPatchRepeatedPrice
open Root (U gapCap)

open Energy.SupportCapacity Exact.Interval
open DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant (arcNorm)
open DiskCovering.N23.Lower.Geometry.RimPatch169Majorant

structure NormCertificate where
  left : ℚ
  right : ℚ
  root : Bounds
  coefficientRoot : Bounds
  deriving DecidableEq,Repr

def sincScale : ℚ:=9973/20000
def normSquare (n : NormCertificate) : ℚ:=n.left^2+n.right^2
def scaleBox (n : NormCertificate) : Bounds:=
  scaleBounds (mulBounds Exact.Interval.ScalarTrigInterval.piBounds n.coefficientRoot) sincScale
def phaseBox (n : NormCertificate) : Bounds:=mulBounds (scaleBox n) n.root
def polyBox (n : NormCertificate) : Bounds:=
  addBounds (addBounds (phaseBox n)
    (scaleBounds (nonnegativePowBounds (phaseBox n) 3) (1/6)))
      (scaleBounds (nonnegativePowBounds (phaseBox n) 5) (3/40))
def polySlopeBox (n : NormCertificate) : Bounds:=
  addBounds (addBounds (pointBounds 1)
    (scaleBounds (nonnegativePowBounds (phaseBox n) 2) (1/2)))
      (scaleBounds (nonnegativePowBounds (phaseBox n) 4) (3/8))
def lossBox (n : NormCertificate) : Bounds:=
  mulBounds (polyBox n) (positiveInvBounds Exact.Interval.ScalarTrigInterval.piBounds)
def normDen (n : NormCertificate) : Bounds:=mulBounds Exact.Interval.ScalarTrigInterval.piBounds n.root
def normPriceBox (n : NormCertificate) : Bounds:=
  mulBounds (mulBounds (scaleBox n) (polySlopeBox n)) (positiveInvBounds (normDen n))
def normIntercept (n : NormCertificate) : ℚ:=
  (normPriceBox n).hi*normSquare n-(lossBox n).lo
def normLeft (n : NormCertificate) : ℚ:=(normPriceBox n).lo*n.left
def normRight (n : NormCertificate) : ℚ:=(normPriceBox n).lo*n.right

def NormFacts (n : NormCertificate) : Prop:=
  0≤n.left ∧ 0≤n.right ∧
  CheckSqrt (pointBounds (normSquare n)) n.root ∧ 0<n.root.lo ∧
  CheckSqrt (pointBounds (169/10)) n.coefficientRoot ∧
  0≤(phaseBox n).lo ∧ 0<(normDen n).lo
instance (n : NormCertificate) : Decidable (NormFacts n):=by unfold NormFacts;infer_instance
def checkNorm (n : NormCertificate) : Bool:=decide (NormFacts n)

structure Certificate where
  side : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  opposite : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  repeated : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate
  near : NormCertificate
  across : NormCertificate
  deriving DecidableEq,Repr

def repeatArcQ : ℚ:=23/500
def oppositeArcQ : ℚ:=61/1000
def sideArcQ : ℚ:=(1-7*gapCap-repeatArcQ-2*oppositeArcQ)/4
def price : ℚ:=3853/1000
def weight : ℚ:=129/500
def limit : ℚ:=2999/1000

def arcIntercept (e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ:=
  e.value-e.eta*e.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError e).hi+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope e).hi*e.anchor
def arcPrice (e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ:=
  (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope e).lo
def repeatedIntercept (e : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate) : ℚ:=
  e.bound+(DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate.negativeSlope e).hi*e.anchor
def repeatedPrice (e : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate) : ℚ:=
  (DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate.negativeSlope e).lo

def sharedPrice (d : Certificate) : ℚ:=
  2*repeatedPrice d.repeated+2*normRight d.near
def sidePrice (d : Certificate) : ℚ:=
  (3/2)*arcPrice d.side+(1+weight)*normLeft d.across
def nearPrice (d : Certificate) : ℚ:=
  arcPrice d.side/2+normLeft d.near+(1-weight)*normLeft d.across
def oppositePrice (d : Certificate) : ℚ:=
  arcPrice d.opposite/2+2*normRight d.across
def totalConstant (d : Certificate) : ℚ:=
  3+4*arcIntercept d.side+arcIntercept d.opposite+2*repeatedIntercept d.repeated+
    2*normIntercept d.near+4*normIntercept d.across

def Facts (d : Certificate) : Prop:=
  d.side.kind=.E ∧ d.opposite.kind=.E ∧
  d.side.eta=0 ∧ d.opposite.eta=0 ∧ d.repeated.eta=0 ∧
  d.side.anchor=sideArcQ ∧ d.opposite.anchor=oppositeArcQ ∧ d.repeated.anchor=repeatArcQ ∧
  d.near.left=d.side.anchor ∧ d.near.right=d.repeated.anchor ∧
  d.across.left=d.side.anchor ∧ d.across.right=d.opposite.anchor ∧
  0≤normLeft d.across ∧ 0≤normRight d.across ∧
  price≤sharedPrice d ∧ price≤sidePrice d ∧ price≤nearPrice d ∧
  0≤oppositePrice d ∧ oppositePrice d≤price ∧
  totalConstant d-price*(1-7*gapCap)+2*(price-oppositePrice d)*gapCap≤limit
instance (d : Certificate) : Decidable (Facts d):=by unfold Facts;infer_instance

def check (d : Certificate) : Bool:=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.side && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.opposite &&
    DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.repeated &&
    checkNorm d.near && checkNorm d.across && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.side=true ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.opposite=true ∧
    DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.repeated=true ∧
    checkNorm d.near=true ∧ checkNorm d.across=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

private theorem norm_facts {n : NormCertificate} (h : checkNorm n=true) : NormFacts n :=
  of_decide_eq_true h

private theorem normRoot_sound {n : NormCertificate} (h : checkNorm n=true) :
    Contains n.root (arcNorm n.left n.right) := by
  have hp:=pointBounds_contains (normSquare n)
  simp only [normSquare,Rat.cast_add,Rat.cast_pow] at hp
  exact Exact.Interval.sqrt (norm_facts h).2.2.1 hp

private theorem scale_sound {n : NormCertificate} (h : checkNorm n=true) :
    Contains (scaleBox n) phaseScale := by
  have hs:=Exact.Interval.sqrt (norm_facts h).2.2.2.2.1 (pointBounds_contains (169/10))
  have hm:=scaleBounds_contains (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hs) sincScale
  convert hm using 1
  all_goals first
    | rfl
    | norm_num only [phaseScale,DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale,sincScale,
    Rat.cast_div,Rat.cast_ofNat]
      ring

private theorem phase_sound {n : NormCertificate} (h : checkNorm n=true) :
    Contains (phaseBox n) (phaseScale*arcNorm n.left n.right) :=
  mulBounds_contains (scale_sound h) (normRoot_sound h)

private theorem polynomial_sound {n : NormCertificate} (h : checkNorm n=true) :
    Contains (polyBox n) (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*arcNorm n.left n.right)) ∧
    Contains (polySlopeBox n) (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope (phaseScale*arcNorm n.left n.right)) := by
  have hp:=(norm_facts h).2.2.2.2.2.1
  have h2:=nonnegativePowBounds_contains hp (phase_sound h) 2
  have h3:=nonnegativePowBounds_contains hp (phase_sound h) 3
  have h4:=nonnegativePowBounds_contains hp (phase_sound h) 4
  have h5:=nonnegativePowBounds_contains hp (phase_sound h) 5
  constructor
  · have hh:=addBounds_contains
      (addBounds_contains (phase_sound h) (scaleBounds_contains h3 (1/6)))
        (scaleBounds_contains h5 (3/40))
    convert hh using 1 <;> first | rfl | (norm_num only [DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]; ring)
  · have hh:=addBounds_contains
      (addBounds_contains (pointBounds_contains 1) (scaleBounds_contains h2 (1/2)))
        (scaleBounds_contains h4 (3/8))
    convert hh using 1 <;> first | rfl | (norm_num only [DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]; ring)

private theorem norm_loss_sound {n : NormCertificate} (h : checkNorm n=true) :
    Contains (lossBox n) (loss n.left n.right) ∧
      Contains (normPriceBox n) (lossPrice n.left n.right) := by
  have hd:=(norm_facts h).2.2.2.2.2.2
  have hpi : 0<Exact.Interval.ScalarTrigInterval.piBounds.lo:=by norm_num [Exact.Interval.ScalarTrigInterval.piBounds]
  have hden:=mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (normRoot_sound h)
  constructor
  · have hh:=mulBounds_contains (polynomial_sound h).1
      (positiveInvBounds_contains hpi Exact.Interval.ScalarTrigInterval.pi_contains)
    simpa only [lossBox,loss,div_eq_mul_inv] using! hh
  · have hh:=mulBounds_contains (mulBounds_contains (scale_sound h) (polynomial_sound h).2)
      (positiveInvBounds_contains hd hden)
    simpa only [normPriceBox,lossPrice,div_eq_mul_inv] using! hh

theorem loss_plane {n : NormCertificate} (h : checkNorm n=true)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (normLeft n : ℝ)*a+(normRight n : ℝ)*b-(normIntercept n : ℝ)≤loss a b := by
  obtain ⟨ha0,hb0,_,hr0,_⟩:=norm_facts h
  have hroot : 0<arcNorm n.left n.right:=
    (show (0 : ℝ)<n.root.lo by exact_mod_cast hr0).trans_le (normRoot_sound h).1
  have ht:=loss_tangent n.left n.right a b hroot
  have hs:=norm_loss_sound h
  have ha0R : (0 : ℝ)≤n.left:=by exact_mod_cast ha0
  have hb0R : (0 : ℝ)≤n.right:=by exact_mod_cast hb0
  have hl:=mul_le_mul_of_nonneg_right hs.2.1
    (add_nonneg (mul_nonneg ha0R ha) (mul_nonneg hb0R hb))
  have hc:=mul_le_mul_of_nonneg_right hs.2.2
    (add_nonneg (sq_nonneg (n.left : ℝ)) (sq_nonneg (n.right : ℝ)))
  simp only [normLeft,normRight,normIntercept,normSquare,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_add,Rat.cast_pow]
  nlinarith only [ht,hs.1.1,hl,hc]

theorem normal_line {e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check e=true) (hk : e.kind=.E) (hη : e.eta=0)
    {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 a≤(arcIntercept e : ℝ)-(arcPrice e : ℝ)*a := by
  have hh:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope h ha
  rw [hk,hη] at hh
  simpa only [arcIntercept,arcPrice,hη,zero_mul,sub_zero,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_zero] using hh

theorem repeated_line {e : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check e=true) (hη : e.eta=0)
    {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 a≤
      (repeatedIntercept e : ℝ)-(repeatedPrice e : ℝ)*a := by
  have hanchor:=DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.anchor_mem h
  have ht:=DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value_le_tangent
    (DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.eta_mem h) hanchor ha
  have hs:=DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.negativeSlope_sound h
  have hv:=DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.envelope_upper h
  have hl:=mul_le_mul_of_nonneg_right hs.1 ha.1
  have hc:=mul_le_mul_of_nonneg_right hs.2 hanchor.1
  rw [hη] at ht hs hv hl hc
  simp only [Rat.cast_zero] at ht hs hv hl hc
  simp only [repeatedIntercept,repeatedPrice,Rat.cast_add,Rat.cast_mul]
  nlinarith only [ht,hv,hl,hc]

private theorem half_E {a : ℝ} (ha : a∈physicalDomain U) :
    Real.arcsin (1/(radialT U a-1))/(2*Real.pi)=pricedEnvelope .E U 0 a/2 := by
  have he:=DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0_eq_profile ha
  change pricedEnvelope .E U 0 a=Real.arcsin (1/(radialT U a-1))/Real.pi at he
  rw [he]
  ring

theorem capacity_plane {e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate} {n : NormCertificate}
    (hE : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check e=true) (hk : e.kind=.E) (hη : e.eta=0)
    (hN : checkNorm n=true) {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity a b≤
      (arcIntercept e : ℝ)/2+1/2+(normIntercept n : ℝ)-
        ((arcPrice e : ℝ)/2+(normLeft n : ℝ))*a-(normRight n : ℝ)*b := by
  have hE':=normal_line hE hk hη ha
  have hN':=loss_plane hN ha.1 hb.1
  have hm:=capacity_le_majorant ha hb
  rw [majorant,half_E ha] at hm
  nlinarith only [hE',hN',hm]

theorem capacity_plane_reversed {e : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate} {n : NormCertificate}
    (hE : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check e=true) (hk : e.kind=.E) (hη : e.eta=0)
    (hN : checkNorm n=true) {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity a b≤
      (arcIntercept e : ℝ)/2+1/2+(normIntercept n : ℝ)-
        ((arcPrice e : ℝ)/2+(normRight n : ℝ))*a-(normLeft n : ℝ)*b := by
  have hE':=normal_line hE hk hη ha
  have hN':=loss_plane hN hb.1 ha.1
  have he : loss b a=loss a b := by
    simp only [loss,DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant.arcNorm,add_comm]
  rw [he] at hN'
  have hm:=capacity_le_majorant ha hb
  rw [majorant,half_E ha] at hm
  nlinarith only [hE',hN',hm]

/-- Inputs 0..5 are the six ORIGINAL owners other than the common
owner z, in their actual four-face port order.
-/
def capacitySum (z : ℝ) (a : Fin 6→ℝ) : ℝ:=
  DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (a 1) z+DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (a 4) z+
  DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (a 0) (max (a 2) (a 3))+
  DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (a 5) (max (a 2) (a 3))+
  DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (a 3) (max (a 0) (a 1))+
  DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (a 2) (max (a 4) (a 5))+
  2*DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 z+pricedEnvelope .E U 0 (a 0)+
    pricedEnvelope .E U 0 (a 5)

theorem capacitySum_plane {d : Certificate} (h : check d=true)
    {z : ℝ} (a : Fin 6→ℝ) (hz : z∈physicalDomain U)
    (ha : ∀ i,a i∈physicalDomain U) :
    capacitySum z a≤(totalConstant d : ℝ)-(sharedPrice d : ℝ)*z-
      (sidePrice d : ℝ)*(a 0+a 5)-(nearPrice d : ℝ)*(a 1+a 4)-
      (oppositePrice d : ℝ)*(a 2+a 3) := by
  obtain ⟨hS,hO,hH,hN,hA,hfacts⟩:=check_parts h
  obtain ⟨hkS,hkO,hηS,hηO,hηH,_,_,_,_,_,_,_,hAL,hAR,_⟩:=hfacts
  have hmax (i j : Fin 6) : max (a i) (a j)∈physicalDomain U:=
    ⟨(ha i).1.trans (le_max_left _ _),max_le (ha i).2 (ha j).2⟩
  have h1:=capacity_plane hS hkS hηS hN (ha 1) hz
  have h4:=capacity_plane hS hkS hηS hN (ha 4) hz
  have h0:=capacity_plane hS hkS hηS hA (ha 0) (hmax 2 3)
  have h5:=capacity_plane hS hkS hηS hA (ha 5) (hmax 2 3)
  have h3:=capacity_plane_reversed hO hkO hηO hA (ha 3) (hmax 0 1)
  have h2:=capacity_plane_reversed hO hkO hηO hA (ha 2) (hmax 4 5)
  have he0:=normal_line hS hkS hηS (ha 0)
  have he5:=normal_line hS hkS hηS (ha 5)
  have hh:=repeated_line hH hηH hz
  have hALR : (0 : ℝ)≤normLeft d.across:=by exact_mod_cast hAL
  have hARR : (0 : ℝ)≤normRight d.across:=by exact_mod_cast hAR
  have h23 : a 2+a 3≤2*max (a 2) (a 3):=by
    linarith only [le_max_left (a 2) (a 3),le_max_right (a 2) (a 3)]
  have h01 : (weight : ℝ)*a 0+(1-(weight : ℝ))*a 1≤max (a 0) (a 1) := by
    norm_num only [weight,Rat.cast_div,Rat.cast_ofNat]
    linarith only [le_max_left (a 0) (a 1),le_max_right (a 0) (a 1)]
  have h45 : (weight : ℝ)*a 5+(1-(weight : ℝ))*a 4≤max (a 4) (a 5) := by
    norm_num only [weight,Rat.cast_div,Rat.cast_ofNat]
    linarith only [le_max_left (a 4) (a 5),le_max_right (a 4) (a 5)]
  have hp23:=mul_le_mul_of_nonneg_left h23 hARR
  have hp01:=mul_le_mul_of_nonneg_left h01 hALR
  have hp45:=mul_le_mul_of_nonneg_left h45 hALR
  simp only [capacitySum,totalConstant,sharedPrice,sidePrice,nearPrice,oppositePrice,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  nlinarith only [h1,h4,h0,h5,h3,h2,he0,he5,hh,hp23,hp01,hp45]

/-- The whole seven-owner physical box, including all boundary arcs.
Only the two original opposite arcs spend an upper arc bound; the
shared owner and the other four owners pay the fixed common price.
-/
theorem bound {d : Certificate} (h : check d=true)
    {z : ℝ} (a : Fin 6→ℝ) (hz : z∈physicalDomain U)
    (ha : ∀ i,a i∈physicalDomain U)
    (hr : 1-7*(gapCap : ℝ)≤z+∑ i,a i) : capacitySum z a≤(limit : ℝ) := by
  have hp:=capacitySum_plane h a hz ha
  have hfacts:=(check_parts h).2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hzP,hsP,hnP,ho0,hoP,hbudget⟩:=hfacts
  have hpz : (price : ℝ)≤sharedPrice d:=by exact_mod_cast hzP
  have hps : (price : ℝ)≤sidePrice d:=by exact_mod_cast hsP
  have hpn : (price : ℝ)≤nearPrice d:=by exact_mod_cast hnP
  have hpo : (0 : ℝ)≤(price : ℝ)-(oppositePrice d : ℝ):=by exact_mod_cast sub_nonneg.mpr hoP
  have h0:=mul_le_mul_of_nonneg_right hpz hz.1
  have h1:=mul_le_mul_of_nonneg_right hps (add_nonneg (ha 0).1 (ha 5).1)
  have h2:=mul_le_mul_of_nonneg_right hpn (add_nonneg (ha 1).1 (ha 4).1)
  have hhi : a 2+a 3≤2*(gapCap : ℝ) := by
    have hmax:=DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap
    linarith only [(ha 2).2,(ha 3).2,hmax]
  have h3:=mul_le_mul_of_nonneg_left hhi hpo
  have h4:=mul_le_mul_of_nonneg_left hr
    (by norm_num [price] : (0 : ℝ)≤price)
  have hB : (totalConstant d : ℝ)-(price : ℝ)*(1-7*(gapCap : ℝ))+
      2*((price : ℝ)-(oppositePrice d : ℝ))*(gapCap : ℝ)≤(limit : ℝ) := by
    exact_mod_cast hbudget
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h4
  change _ ≤ (price : ℝ) * (z+(a 0+(a 1+(a 2+(a 3+(a 4+(a 5+0))))))) at h4
  linarith only [hp,h0,h1,h2,h3,h4,hB]

end
end DiskCovering.N23.Lower.Geometry.FourPatchRepeatedPrice
