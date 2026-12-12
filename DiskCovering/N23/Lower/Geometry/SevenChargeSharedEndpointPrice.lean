module

public import DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate
public import DiskCovering.N23.Lower.Geometry.R1ClusterZeroEnvelope
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Three fixed E tangents and one two-variable norm support price the
entire common-endpoint C7 capacity. The norm support uses the continuous
3253/200 radial inequality and fifth-order arcsine loss. Its only new
arithmetic inputs are two square-root intervals. The far paired max
pays its two original owner arcs with one fixed rational split.

The finite-set consumer keeps four original rim charges, including the
actual far mate. No angular subdivision or geometric enumeration is
part of the checker or soundness theorem.
-/
namespace DiskCovering.N23.Lower.Geometry.SevenChargeSharedEndpointPrice
open Root (U gapCap)

open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant

structure Certificate where
  shared : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  linked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  ordinary : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  normRoot : Bounds
  coefficientRoot : Bounds
  deriving DecidableEq,Repr

def price : ℚ:=6422/5000
def maxWeight : ℚ:=3197/10000
def limit : ℚ:=19999/20000
def sincScale : ℚ:=9973/20000

def normSquare (d : Certificate) : ℚ:=d.shared.anchor^2+d.linked.anchor^2
def phaseScaleBox (d : Certificate) : Bounds:=
  scaleBounds (mulBounds Exact.Interval.ScalarTrigInterval.piBounds d.coefficientRoot) sincScale
def phaseBox (d : Certificate) : Bounds:=mulBounds (phaseScaleBox d) d.normRoot
def polyBox (d : Certificate) : Bounds:=
  addBounds (addBounds (phaseBox d)
    (scaleBounds (nonnegativePowBounds (phaseBox d) 3) (1/6)))
      (scaleBounds (nonnegativePowBounds (phaseBox d) 5) (3/40))
def polySlopeBox (d : Certificate) : Bounds:=
  addBounds (addBounds (pointBounds 1)
    (scaleBounds (nonnegativePowBounds (phaseBox d) 2) (1/2)))
      (scaleBounds (nonnegativePowBounds (phaseBox d) 4) (3/8))
def lossBox (d : Certificate) : Bounds:=
  mulBounds (polyBox d) (positiveInvBounds Exact.Interval.ScalarTrigInterval.piBounds)
def normDen (d : Certificate) : Bounds:=mulBounds Exact.Interval.ScalarTrigInterval.piBounds d.normRoot
def normPriceBox (d : Certificate) : Bounds:=
  mulBounds (mulBounds (phaseScaleBox d) (polySlopeBox d)) (positiveInvBounds (normDen d))
def normIntercept (d : Certificate) : ℚ:=
  (normPriceBox d).hi*normSquare d-(lossBox d).lo
def normLeft (d : Certificate) : ℚ:=(normPriceBox d).lo*d.shared.anchor
def normRight (d : Certificate) : ℚ:=(normPriceBox d).lo*d.linked.anchor

def arcIntercept (a : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ:=
  a.value-a.eta*a.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError a).hi+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope a).hi*a.anchor
def sharedSlope (d : Certificate) : ℚ:=(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.shared).lo
def linkedSlope (d : Certificate) : ℚ:=(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.linked).lo
def ordinarySlope (d : Certificate) : ℚ:=(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.ordinary).lo
def pairConstant (d : Certificate) : ℚ:=
  arcIntercept d.shared/2+1/2+normIntercept d+arcIntercept d.linked
def totalConstant (d : Certificate) : ℚ:=pairConstant d+3*arcIntercept d.ordinary

def Facts (d : Certificate) : Prop:=
  d.shared.kind=.E ∧ d.linked.kind=.E ∧ d.ordinary.kind=.E ∧
  d.shared.eta=0 ∧ d.linked.eta=0 ∧ d.ordinary.eta=0 ∧
  0≤d.shared.anchor ∧ 0≤d.linked.anchor ∧
  CheckSqrt (pointBounds (normSquare d)) d.normRoot ∧ 0<d.normRoot.lo ∧
  CheckSqrt (pointBounds (3253/200)) d.coefficientRoot ∧
  0≤(phaseBox d).lo ∧ 0<(normDen d).lo ∧
  0≤normRight d ∧
  price≤sharedSlope d/2+normLeft d ∧
  price≤linkedSlope d+maxWeight*normRight d ∧
  price≤(1-maxWeight)*normRight d ∧ price≤ordinarySlope d ∧
  totalConstant d-price*(1-8*gapCap)≤limit

instance (d : Certificate) : Decidable (Facts d):=by unfold Facts;infer_instance

def check (d : Certificate) : Bool:=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.shared && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.linked &&
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.shared=true ∧ DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.linked=true ∧
      DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.ordinary=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

private theorem normRoot_sound {d : Certificate} (h : check d=true) :
    Contains d.normRoot (arcNorm d.shared.anchor d.linked.anchor) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr,_⟩:=check_parts h
  have hp:=pointBounds_contains (normSquare d)
  simp only [normSquare,Rat.cast_add,Rat.cast_pow] at hp
  exact Exact.Interval.sqrt hr hp

private theorem phaseScale_sound {d : Certificate} (h : check d=true) :
    Contains (phaseScaleBox d) phaseScale := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩:=check_parts h
  have hs:=Exact.Interval.sqrt hc (pointBounds_contains (3253/200))
  have hm:=scaleBounds_contains (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hs) sincScale
  convert hm using 1
  all_goals first
    | rfl
    | norm_num only [phaseScale,DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale,sincScale,
    Rat.cast_div,Rat.cast_ofNat]
      ring

private theorem phase_sound {d : Certificate} (h : check d=true) :
    Contains (phaseBox d) (phaseScale*arcNorm d.shared.anchor d.linked.anchor) :=
  mulBounds_contains (phaseScale_sound h) (normRoot_sound h)

private theorem polynomial_sound {d : Certificate} (h : check d=true) :
    Contains (polyBox d) (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly
      (phaseScale*arcNorm d.shared.anchor d.linked.anchor)) ∧
    Contains (polySlopeBox d) (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope
      (phaseScale*arcNorm d.shared.anchor d.linked.anchor)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩:=check_parts h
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

private theorem norm_loss_sound {d : Certificate} (h : check d=true) :
    Contains (lossBox d) (loss d.shared.anchor d.linked.anchor) ∧
      Contains (normPriceBox d) (lossPrice d.shared.anchor d.linked.anchor) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,_⟩:=check_parts h
  have hpi : 0<Exact.Interval.ScalarTrigInterval.piBounds.lo:=by norm_num [Exact.Interval.ScalarTrigInterval.piBounds]
  have hden:=mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains (normRoot_sound h)
  constructor
  · have hh:=mulBounds_contains (polynomial_sound h).1
      (positiveInvBounds_contains hpi Exact.Interval.ScalarTrigInterval.pi_contains)
    simpa only [lossBox,loss,div_eq_mul_inv] using! hh
  · have hh:=mulBounds_contains (mulBounds_contains (phaseScale_sound h) (polynomial_sound h).2)
      (positiveInvBounds_contains hd hden)
    simpa only [normPriceBox,lossPrice,div_eq_mul_inv] using! hh

private theorem loss_plane {d : Certificate} (h : check d=true)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (normLeft d : ℝ)*a+(normRight d : ℝ)*b-(normIntercept d : ℝ)≤loss a b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha0,hb0,_,hr0,_⟩:=check_parts h
  have hroot : 0<arcNorm d.shared.anchor d.linked.anchor :=
    (show (0 : ℝ)<d.normRoot.lo by exact_mod_cast hr0).trans_le (normRoot_sound h).1
  have ht:=loss_tangent d.shared.anchor d.linked.anchor a b hroot
  have hs:=norm_loss_sound h
  have ha0R : (0 : ℝ)≤d.shared.anchor:=by exact_mod_cast ha0
  have hb0R : (0 : ℝ)≤d.linked.anchor:=by exact_mod_cast hb0
  have hlinear:=mul_le_mul_of_nonneg_right hs.2.1
    (add_nonneg (mul_nonneg ha0R ha) (mul_nonneg hb0R hb))
  have hconstant:=mul_le_mul_of_nonneg_right hs.2.2
    (add_nonneg (sq_nonneg (d.shared.anchor : ℝ)) (sq_nonneg (d.linked.anchor : ℝ)))
  simp only [normLeft,normRight,normIntercept,normSquare,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_add,Rat.cast_pow]
  nlinarith only [ht,hs.1.1,hlinear,hconstant]

private theorem normal_line {a : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check a=true) (hk : a.kind=.E) (hη : a.eta=0)
    {x : ℝ} (hx : x∈physicalDomain U) :
    pricedEnvelope .E U 0 x≤(arcIntercept a : ℝ)-
      ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope a).lo : ℝ)*x := by
  have hh:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope h hx
  rw [hk,hη] at hh
  simpa only [arcIntercept,hη,zero_mul,sub_zero,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_zero] using hh

theorem shared_capacity_plane {d : Certificate} (h : check d=true)
    {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity z b≤
      (arcIntercept d.shared : ℝ)/2+1/2+(normIntercept d : ℝ)-
        ((sharedSlope d : ℝ)/2+(normLeft d : ℝ))*z-(normRight d : ℝ)*b := by
  obtain ⟨hs,_,_,hks,_,_,hηs,_⟩:=check_parts h
  have hf:=normal_line hs hks hηs hz
  have hl:=loss_plane h hz.1 hb.1
  have hc:=capacity_le_majorant hz hb
  have he:=DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0_eq_profile hz
  change pricedEnvelope .E U 0 z=Real.arcsin (1/(radialT U z-1))/Real.pi at he
  have hhalf : Real.arcsin (1/(radialT U z-1))/(2*Real.pi)=
      pricedEnvelope .E U 0 z/2 := by rw [he];ring
  rw [majorant,hhalf] at hc
  change DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity z b≤
    (arcIntercept d.shared : ℝ)/2+1/2+(normIntercept d : ℝ)-
      (((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.shared).lo : ℝ)/2+(normLeft d : ℝ))*z-
      (normRight d : ℝ)*b
  nlinarith only [hf,hl,hc]

private theorem max_split (v x : ℝ) :
    (maxWeight : ℝ)*x+(1-(maxWeight : ℝ))*v≤max v x := by
  norm_num only [maxWeight,Rat.cast_div,Rat.cast_ofNat]
  linarith only [le_max_left v x,le_max_right v x]

theorem pair_linear {d : Certificate} (h : check d=true)
    {z v x : ℝ} (hz : z∈physicalDomain U) (hv : v∈physicalDomain U)
    (hx : x∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity z (max v x)+pricedEnvelope .E U 0 x≤
      (pairConstant d : ℝ)-(price : ℝ)*(z+v+x) := by
  obtain ⟨_,hxC,_,_,hkx,_,_,hηx,_,_,_,_,_,_,_,_,hnr,hzP,hxP,hvP,_⟩:=check_parts h
  have hm : max v x∈physicalDomain U:=
    ⟨le_trans hv.1 (le_max_left _ _),max_le hv.2 hx.2⟩
  have hcap:=shared_capacity_plane h hz hm
  have hn:=normal_line hxC hkx hηx hx
  have hright : (0 : ℝ)≤(normRight d : ℝ):=by exact_mod_cast hnr
  have hmax:=mul_le_mul_of_nonneg_left (max_split v x) hright
  have hpz : (price : ℝ)≤(sharedSlope d : ℝ)/2+(normLeft d : ℝ):=by exact_mod_cast hzP
  have hpx : (price : ℝ)≤(linkedSlope d : ℝ)+(maxWeight : ℝ)*(normRight d : ℝ):=by exact_mod_cast hxP
  have hpv : (price : ℝ)≤(1-(maxWeight : ℝ))*(normRight d : ℝ):=by exact_mod_cast hvP
  have hzpay:=mul_le_mul_of_nonneg_right hpz hz.1
  have hxpay:=mul_le_mul_of_nonneg_right hpx hx.1
  have hvpay:=mul_le_mul_of_nonneg_right hpv hv.1
  simp only [pairConstant,linkedSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at *
  nlinarith only [hcap,hn,hmax,hzpay,hxpay,hvpay]

private theorem ordinary_line {d : Certificate} (h : check d=true)
    {x : ℝ} (hx : x∈physicalDomain U) :
    pricedEnvelope .E U 0 x≤(arcIntercept d.ordinary : ℝ)-(price : ℝ)*x := by
  obtain ⟨_,_,hn,_,_,hk,_,_,hη,_,_,_,_,_,_,_,_,_,_,_,hs,_⟩:=check_parts h
  have hp : (price : ℝ)≤((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.ordinary).lo : ℝ):=
    by exact_mod_cast hs
  have hh:=mul_le_mul_of_nonneg_right hp hx.1
  exact (normal_line hn hk hη hx).trans (by linarith only [hh])

/-- Four actual E charges, with their actual far mate selected by e.
The other three charges are handled as a finite set, without ordering
or enumerating their physical face types.
-/
theorem finite_bound {d : Certificate} (h : check d=true)
    {α : Type*} [DecidableEq α] (K : Finset α) (e : α) (he : e∈K)
    (hcard : K.card=4) (a : α→ℝ) {z v : ℝ}
    (hz : z∈physicalDomain U) (hv : v∈physicalDomain U)
    (ha : ∀ i∈K,a i∈physicalDomain U)
    (hr : 1-8*(gapCap : ℝ)≤z+v+∑ i∈K,a i) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity z (max v (a e))+
      (∑ i∈K,pricedEnvelope .E U 0 (a i))≤(limit : ℝ) := by
  have hp:=pair_linear h hz hv (ha e he)
  have hrest:=Finset.sum_le_sum (s:=K.erase e)
    (fun i hi=>ordinary_line h (ha i (Finset.mem_of_mem_erase hi)))
  have hc : (K.erase e).card=3:=by rw [Finset.card_erase_of_mem he,hcard]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,hc,nsmul_eq_mul,
    ←Finset.mul_sum] at hrest
  have hf:=Finset.sum_erase_add K (fun i=>pricedEnvelope .E U 0 (a i)) he
  have harc:=Finset.sum_erase_add K a he
  have hfacts:=(check_parts h).2.2.2
  rcases hfacts with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb⟩
  have hbudget : (totalConstant d : ℝ)-(price : ℝ)*(1-8*(gapCap : ℝ))≤(limit : ℝ):=
    by exact_mod_cast hb
  have hprice : (0 : ℝ)≤(price : ℝ):=by norm_num [price]
  have hresource:=mul_le_mul_of_nonneg_left hr hprice
  simp only [totalConstant,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at hbudget
  norm_num only [Nat.cast_ofNat] at hrest
  rw [← harc] at hresource
  linarith only [hp,hrest,hf,hbudget,hresource]

end
end DiskCovering.N23.Lower.Geometry.SevenChargeSharedEndpointPrice
