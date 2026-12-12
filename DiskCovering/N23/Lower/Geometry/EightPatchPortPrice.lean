module

public import DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate
public import DiskCovering.N23.Lower.Geometry.R1ClusterZeroEnvelope
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Eight actual directed patch ports. Their two arc sums are each at
least the original eight-owner resource. The shared-endpoint capacities
therefore sum to less than three. One fixed E value/tangent record and
two square-root intervals suffice; the norm derivative is kept exact
and its sign, rather than a numerical bound, pays the two arc resources.
-/
namespace DiskCovering.N23.Lower.Geometry.EightPatchPortPrice
open Root (U gapCap)

open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.RimPatchTurnMajorant
open scoped BigOperators

def anchor : ℚ:=(1-6*gapCap)/8
def limit : ℚ:=29999/10000

structure Certificate where
  normal : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  normRoot : Bounds
  coefficientRoot : Bounds
  deriving DecidableEq,Repr

def phaseScaleBox (d : Certificate) : Bounds:=
  scaleBounds (mulBounds Exact.Interval.ScalarTrigInterval.piBounds d.coefficientRoot) (9973/20000)
def phaseBox (d : Certificate) : Bounds:=mulBounds (phaseScaleBox d) d.normRoot
def polyBox (d : Certificate) : Bounds:=
  addBounds (addBounds (phaseBox d)
    (scaleBounds (nonnegativePowBounds (phaseBox d) 3) (1/6)))
      (scaleBounds (nonnegativePowBounds (phaseBox d) 5) (3/40))
def lossBox (d : Certificate) : Bounds:=
  mulBounds (polyBox d) (positiveInvBounds Exact.Interval.ScalarTrigInterval.piBounds)
def normalSlope (d : Certificate) : ℚ:=(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).lo
def normalIntercept (d : Certificate) : ℚ:=
  d.normal.value-d.normal.eta*d.normal.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.normal).hi+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.normal).hi*d.normal.anchor
def budget (d : Certificate) : ℚ:=
  4*(normalIntercept d-normalSlope d*anchor)+4-8*(lossBox d).lo

def Facts (d : Certificate) : Prop:=
  d.normal.kind=.E ∧ d.normal.eta=0 ∧ d.normal.anchor=anchor ∧
  CheckSqrt (pointBounds (2*anchor^2)) d.normRoot ∧ 0<d.normRoot.lo ∧
  CheckSqrt (pointBounds (3253/200)) d.coefficientRoot ∧
  0≤(phaseBox d).lo ∧ 0≤normalSlope d ∧ budget d≤limit

instance (d : Certificate) : Decidable (Facts d):=by unfold Facts;infer_instance

def check (d : Certificate) : Bool:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.normal=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1,of_decide_eq_true h.2⟩

noncomputable section

theorem anchor_pos : (0 : ℝ)<(anchor : ℝ):=by norm_num [anchor,gapCap]

private theorem normRoot_sound {d : Certificate} (h : check d=true) :
    Contains d.normRoot (arcNorm anchor anchor) := by
  obtain ⟨_,_,_,_,hr,_⟩:=check_parts h
  have hs:=Exact.Interval.sqrt hr (pointBounds_contains (2*anchor^2))
  have he : ((2*anchor^2 : ℚ) : ℝ)=(anchor : ℝ)^2+(anchor : ℝ)^2 := by
    push_cast
    ring
  rw [he] at hs
  exact hs

private theorem phaseScale_sound {d : Certificate} (h : check d=true) :
    Contains (phaseScaleBox d) phaseScale := by
  obtain ⟨_,_,_,_,_,_,hr,_⟩:=check_parts h
  have hs:=Exact.Interval.sqrt hr (pointBounds_contains (3253/200))
  have hm:=scaleBounds_contains (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hs) (9973/20000)
  convert hm using 1
  all_goals first
    | rfl
    | norm_num only [phaseScale,DiskCovering.N23.Lower.Geometry.RadialHalfArc.scale,
    Rat.cast_div,Rat.cast_ofNat]
      ring

private theorem phase_sound {d : Certificate} (h : check d=true) :
    Contains (phaseBox d) (phaseScale*arcNorm anchor anchor) :=
  mulBounds_contains (phaseScale_sound h) (normRoot_sound h)

private theorem loss_sound {d : Certificate} (h : check d=true) :
    Contains (lossBox d) (loss anchor anchor) := by
  obtain ⟨_,_,_,_,_,_,_,hp,_⟩:=check_parts h
  have h3:=nonnegativePowBounds_contains hp (phase_sound h) 3
  have h5:=nonnegativePowBounds_contains hp (phase_sound h) 5
  have ht:=addBounds_contains
    (addBounds_contains (phase_sound h) (scaleBounds_contains h3 (1/6)))
      (scaleBounds_contains h5 (3/40))
  have hpoly : Contains (polyBox d)
      (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly (phaseScale*arcNorm anchor anchor)) := by
    convert ht using 1 <;> first | rfl | (norm_num only [DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]; ring)
  have hpi : 0<Exact.Interval.ScalarTrigInterval.piBounds.lo:=by norm_num [Exact.Interval.ScalarTrigInterval.piBounds]
  have hv:=mulBounds_contains hpoly
    (positiveInvBounds_contains hpi Exact.Interval.ScalarTrigInterval.pi_contains)
  simpa only [lossBox,loss,div_eq_mul_inv] using! hv

private theorem normal_line {d : Certificate} (h : check d=true)
    {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U 0 a≤(normalIntercept d : ℝ)-(normalSlope d : ℝ)*a := by
  obtain ⟨hn,hk,hη,_⟩:=check_parts h
  have hv:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hn ha
  rw [hk,hη] at hv
  simpa only [normalIntercept,normalSlope,hη,zero_mul,sub_zero,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_zero] using hv

private theorem capacity_half_normal {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity a b≤pricedEnvelope .E U 0 a/2+1/2-loss a b := by
  have h:=capacity_le_majorant ha hb
  have he:=DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0_eq_profile ha
  change pricedEnvelope .E U 0 a=Real.arcsin (1/(radialT U a-1))/Real.pi at he
  have hh : Real.arcsin (1/(radialT U a-1))/(2*Real.pi)=
      pricedEnvelope .E U 0 a/2 := by rw [he];ring
  simpa only [majorant,hh] using h

/-- Two original arc sums, both tied to permutations of the same
eight physical port arcs. The second sum may only increase when the
actual far endpoint retains its paired maximum.
-/
theorem sum_bound {d : Certificate} (h : check d=true)
    {α : Type*} [Fintype α] (hc : Fintype.card α=8) (a b : α→ℝ)
    (ha : ∀ i,a i∈physicalDomain U) (hb : ∀ i,b i∈physicalDomain U)
    (hra : 1-6*(gapCap : ℝ)≤∑ i,a i)
    (hrb : 1-6*(gapCap : ℝ)≤∑ i,b i) :
    (∑ i,DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (a i) (b i))≤(limit : ℝ) := by
  classical
  have hanchor : 8*(anchor : ℝ)=1-6*(gapCap : ℝ) := by
    norm_num only [anchor,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
    ring
  obtain ⟨_,_,_,_,_,hr0,_,_,hn0,hbudget⟩:=check_parts h
  have hroot : 0<arcNorm anchor anchor :=
    (show (0 : ℝ)<d.normRoot.lo by exact_mod_cast hr0).trans_le (normRoot_sound h).1
  let q:ℝ:=lossPrice anchor anchor*(anchor : ℝ)
  have hq : 0≤q := by
    have hp : 0<lossPrice anchor anchor := by
      unfold lossPrice
      exact div_pos (mul_pos phaseScale_pos (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.slope_pos _))
        (mul_pos Real.pi_pos hroot)
    exact mul_nonneg hp.le anchor_pos.le
  have hlower (i : α) : loss anchor anchor+q*(a i+b i-2*(anchor : ℝ))≤loss (a i) (b i) := by
    have ht:=loss_tangent anchor anchor (a i) (b i) hroot
    dsimp only [q]
    nlinarith only [ht]
  have hl:=Finset.sum_le_sum (s:=(Finset.univ : Finset α)) (fun i _=>hlower i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,hc,nsmul_eq_mul,←Finset.mul_sum] at hl
  have hresource : 0≤(∑ i,a i)+(∑ i,b i)-16*(anchor : ℝ) := by
    linarith only [hra,hrb,hanchor]
  have hpay:=mul_nonneg hq hresource
  have hloss : 8*((lossBox d).lo : ℝ)≤∑ i,loss (a i) (b i) := by
    have hv:=(loss_sound h).1
    norm_num only [Nat.cast_ofNat] at hl
    nlinarith only [hl,hpay,hv]
  have hn:=Finset.sum_le_sum (s:=(Finset.univ : Finset α)) (fun i _=>normal_line h (ha i))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,
    ←Finset.mul_sum] at hn
  have hn0R : (0 : ℝ)≤(normalSlope d : ℝ):=by exact_mod_cast hn0
  have hnpay:=mul_le_mul_of_nonneg_left hra hn0R
  rw [←hanchor] at hnpay
  have hcap:=Finset.sum_le_sum (s:=(Finset.univ : Finset α))
    (fun i _=>capacity_half_normal (ha i) (hb i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] at hcap
  have hbudgetR : 4*((normalIntercept d : ℝ)-(normalSlope d : ℝ)*(anchor : ℝ))+
      4-8*((lossBox d).lo : ℝ)≤(limit : ℝ) := by
    unfold budget at hbudget
    exact_mod_cast hbudget
  rw [← Finset.sum_div] at hcap
  norm_num only [Nat.cast_ofNat] at hcap hn
  nlinarith only [hcap,hn,hnpay,hanchor,hloss,hbudgetR]

end
end DiskCovering.N23.Lower.Geometry.EightPatchPortPrice
