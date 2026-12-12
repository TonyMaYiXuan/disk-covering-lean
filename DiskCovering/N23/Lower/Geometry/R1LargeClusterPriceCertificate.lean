module

public import DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate
public import DiskCovering.Energy.Analytic.ChordPhaseTangent

@[expose] public section

/-! Two prescribed cluster spans, 13/50 and 53/200. Each accepted
point supplies an interval for the actual coupled profile and its
derivative. Its full-domain tangent is an analytic theorem, not a
sampled assumption. The two resulting total-span lines have opposite
slopes and an exact rational convex combination below one.
-/
namespace DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate
open Root (U U_pos gapCap upperRadiusQ)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate
open scoped BigOperators

def etaQ : ℚ := 23/100
def epsilonQ : ℚ := 207/2500
def betaQ : ℚ := 183043/100000
def limit : ℚ := 999999/1000000
def baseRadius : ℚ := betaQ*upperRadiusQ
def basePower : ℚ := 1+baseRadius^2-(3*upperRadiusQ)^2

structure Point where
  delta : ℚ
  zero : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  outside : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  zeroLower : ℚ
  sinLower : Bounds
  cosLower : Bounds
  sinDelta : Bounds
  cosDelta : Bounds
  lensRoot : Bounds
  deriving DecidableEq, Repr

def outsideSlope (p : Point) : ℚ := (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope p.outside).lo
def outsideIntercept (p : Point) : ℚ :=
  p.outside.value-p.outside.eta*p.outside.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError p.outside).hi+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope p.outside).hi*p.outside.anchor
def lensRadicand (p : Point) : Bounds :=
  subBounds (pointBounds ((3*upperRadiusQ)^2)) (nonnegativePowBounds p.sinDelta 2)
def radialBounds (p : Point) : Bounds :=
  scaleBounds (subBounds p.cosDelta p.lensRoot) upperRadiusQ⁻¹
def radialFirstBounds (p : Point) : Bounds :=
  mulBounds (mulBounds (mulBounds Energy.Analytic.ChordPhaseCertificate.piBounds p.sinDelta)
    (radialBounds p)) (positiveInvBounds p.lensRoot)
def zeroBounds (p : Point) : Bounds :=
  ⟨p.zeroLower,p.zero.value-p.zero.eta*p.zero.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError p.zero).hi⟩
def factorBounds (p : Point) : Bounds :=
  subBounds (pointBounds 1) (scaleBounds
    (subBounds (radialBounds p) (pointBounds epsilonQ)) etaQ)
def gBounds (p : Point) : Bounds := mulBounds (factorBounds p) (zeroBounds p)
def gFirstBounds (p : Point) : Bounds :=
  addBounds (scaleBounds (mulBounds (radialFirstBounds p) (zeroBounds p)) (-etaQ))
    (scaleBounds (mulBounds (factorBounds p) (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope p.zero)) (-1/2))
def lineSlope (p : Point) : ℚ := 2*(gFirstBounds p).hi+outsideSlope p
def lineIntercept (p : Point) : ℚ :=
  4*(gBounds p).hi-4*p.delta*(gFirstBounds p).lo+4*outsideIntercept p-
    outsideSlope p*(1-2*gapCap)+2*etaQ

def Tags (p : Point) : Prop :=
  p.zero.kind=.E ∧ p.zero.eta=0 ∧ p.outside.kind=.E ∧ p.outside.eta=etaQ ∧
  p.zero.anchor=(p.delta-2*gapCap)/2 ∧
  p.outside.anchor=(1-2*p.delta-2*gapCap)/4

def DomainFacts (p : Point) : Prop :=
  1/4<p.delta ∧ p.delta<1/2 ∧ 0≤p.sinDelta.lo ∧
  p.sinDelta.hi<3*upperRadiusQ ∧ CheckSqrt (lensRadicand p) p.lensRoot ∧
  0<p.lensRoot.lo

def LowerFacts (p : Point) : Prop :=
  0≤p.zeroLower ∧ p.zeroLower<1/2 ∧ 0≤p.sinLower.lo ∧ 0<p.cosLower.lo ∧
  p.sinLower.hi*((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.shifted p.zero).hi-p.zero.cosPhase.lo)≤
    p.zero.sinPhase.lo*p.cosLower.lo

def PointFacts (p : Point) : Prop :=
  Tags p ∧ DomainFacts p ∧ LowerFacts p ∧ 0≤outsideSlope p

instance (p : Point) : Decidable (PointFacts p) := by
  unfold PointFacts Tags DomainFacts LowerFacts
  infer_instance

def pointCheck (p : Point) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.zero && (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.outside &&
    (checkSinPi p.delta p.sinDelta && (checkCosPi p.delta p.cosDelta &&
    (checkSinPi p.zeroLower p.sinLower && (checkCosPi p.zeroLower p.cosLower &&
      decide (PointFacts p))))))

structure AcceptedPoint (p : Point) : Prop where
  zero : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.zero=true
  outside : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check p.outside=true
  sinDelta : checkSinPi p.delta p.sinDelta=true
  cosDelta : checkCosPi p.delta p.cosDelta=true
  sinLower : checkSinPi p.zeroLower p.sinLower=true
  cosLower : checkCosPi p.zeroLower p.cosLower=true
  tags : Tags p
  domain : DomainFacts p
  lower : LowerFacts p
  outsideSlope : 0≤outsideSlope p

theorem point_parts {p : Point} (h : pointCheck p=true) : AcceptedPoint p := by
  unfold pointCheck at h
  simp only [Bool.and_eq_true] at h
  have hf:=of_decide_eq_true h.2.2.2.2.2.2
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    hf.1,hf.2.1,hf.2.2.1,hf.2.2.2⟩

structure Certificate where
  at26 : Point
  at265 : Point
  lossSin : Bounds
  deriving DecidableEq, Repr

def weight (d : Certificate) : ℚ :=
  -lineSlope d.at265/(lineSlope d.at26-lineSlope d.at265)
def budget (d : Certificate) : ℚ :=
  weight d*lineIntercept d.at26+(1-weight d)*lineIntercept d.at265
def BaseFacts (d : Certificate) : Prop :=
  0<baseRadius ∧ 2*baseRadius^2<1 ∧ 0<basePower ∧ 2*baseRadius^2<basePower^2 ∧
  0≤(betaQ-epsilonQ)/6 ∧ (betaQ-epsilonQ)/6≤1/2 ∧
  0≤d.lossSin.lo ∧ d.lossSin.hi^2≤3*betaQ^2/16
def Facts (d : Certificate) : Prop :=
  d.at26.delta=13/50 ∧ d.at265.delta=53/200 ∧ BaseFacts d ∧
  0<lineSlope d.at26 ∧ lineSlope d.at265<0 ∧
  0≤weight d ∧ weight d≤1 ∧
  weight d*lineSlope d.at26+(1-weight d)*lineSlope d.at265=0 ∧ budget d≤limit

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts BaseFacts
  infer_instance

def check (d : Certificate) : Bool :=
  pointCheck d.at26 && (pointCheck d.at265 &&
    (checkSinPi ((betaQ-epsilonQ)/6) d.lossSin && decide (Facts d)))

theorem check_parts {d : Certificate} (h : check d=true) :
    pointCheck d.at26=true ∧ pointCheck d.at265=true ∧
      checkSinPi ((betaQ-epsilonQ)/6) d.lossSin=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1,h.2.1,h.2.2.1,of_decide_eq_true h.2.2.2⟩

noncomputable section

theorem point_delta_mem {p : Point} (h : pointCheck p=true) :
    (p.delta : ℝ)∈Set.Ioo (1/4) DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.upper := by
  obtain ⟨hd0,hd1,hs0,hsU,_,_⟩:=(point_parts h).domain
  have hdR0 : (1/4 : ℝ)<p.delta := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr hd0
  have hdR1 : (p.delta : ℝ)<1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr hd1
  have hs:=checkSinPi_sound (point_parts h).sinDelta
  have hsin : Real.sin (Real.pi*(p.delta : ℝ))<3*U :=
    hs.2.trans_lt (by
      change (p.sinDelta.hi : ℝ) < 3*(upperRadiusQ : ℝ)
      simpa only [Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr hsU)
  refine ⟨hdR0,?_⟩
  by_contra! hn
  have he : Real.arcsin (3*U)≤Real.pi*(p.delta : ℝ) := by
    change Real.arcsin (3*U)/Real.pi≤(p.delta : ℝ) at hn
    apply (div_le_iff₀ Real.pi_pos).mp at hn
    simpa only [DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.upper,mul_comm] using hn
  have hh:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin (3*U))
    (by nlinarith [Real.pi_pos] : Real.pi*(p.delta : ℝ)≤Real.pi/2) he
  rw [Real.sin_arcsin (by linarith [U_pos] : -1≤3*U)
    (by linarith [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter] : 3*U≤1)] at hh
  linarith only [hsin,hh]

theorem zero_anchor_eq {p : Point} (h : pointCheck p=true) :
    (p.zero.anchor : ℝ)=DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.arc p.delta := by
  have ht:=(point_parts h).tags.2.2.2.2.1
  dsimp only [DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.arc]
  exact_mod_cast ht

/-- An independent lower point bound is evaluated at the one original
rational trial phase. It is never asserted to be the exact optimizer.
-/
theorem zero_lower {p : Point} (h : pointCheck p=true) :
    (p.zeroLower : ℝ)≤DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0 (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.arc p.delta) := by
  have hp:=point_parts h
  obtain ⟨hkind,hprice,_,_,_,_⟩:=hp.tags
  obtain ⟨hl0,hl1,hsl,hcl,hgate⟩:=hp.lower
  have ht:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.trig_sound hp.zero
  have hx:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.shifted_sound hp.zero
  simp only [hkind,Energy.SupportCapacity.PricedKind.shift,Nat.cast_one] at hx
  have hs:=checkSinPi_sound hp.sinLower
  have hc:=checkCosPi_sound hp.cosLower
  have hs0 : 0≤Real.sin (Real.pi*(p.zeroLower : ℝ)) :=
    (show (0 : ℝ) ≤ p.sinLower.lo by exact_mod_cast hsl).trans hs.1
  have hc0 : 0<Real.cos (Real.pi*(p.zeroLower : ℝ)) :=
    (show (0 : ℝ) < p.cosLower.lo by exact_mod_cast hcl).trans_le hc.1
  have hd0 : 0<radialT U p.zero.anchor-1-Real.cos (Real.pi*(p.zero.phase : ℝ)) := by
    have hrad:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial
      ⟨(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hp.zero).1,(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hp.zero).2.le⟩).2.2.1
    linarith [Real.cos_le_one (Real.pi*(p.zero.phase : ℝ))]
  have hsinp0 : 0≤Real.sin (Real.pi*(p.zero.phase : ℝ)) := by
    have hf:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check_facts hp.zero
    obtain ⟨_,_,_,_,hu0,hu1,_⟩:=hf
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (by exact_mod_cast hu0))
      (by
        have huR : (p.zero.phase : ℝ) ≤ 1/2 := by
          simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hu1
        nlinarith only [huR,Real.pi_pos])
  have hden := sub_le_sub hx.2 ht.2.2.2.1.1
  have hg : (p.sinLower.hi : ℝ)*
      ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.shifted p.zero).hi-p.zero.cosPhase.lo)≤
      (p.zero.sinPhase.lo : ℝ)*p.cosLower.lo := by exact_mod_cast hgate
  have hlhs:=mul_le_mul hs.2 hden hd0.le (hs0.trans hs.2)
  have hrhs:=mul_le_mul ht.2.2.1.1 hc.1
    (show (0 : ℝ)≤p.cosLower.lo by exact_mod_cast hcl.le) hsinp0
  have harg : Real.tan (Real.pi*(p.zeroLower : ℝ))≤
      Real.sin (Real.pi*(p.zero.phase : ℝ))/
        (radialT U p.zero.anchor-1-Real.cos (Real.pi*(p.zero.phase : ℝ))) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_div_iff₀ hc0 hd0).mpr
    have hh:=hlhs.trans (hg.trans hrhs)
    simpa only [hkind,Energy.SupportCapacity.PricedKind.shift,Nat.cast_one] using hh
  have hat:=Real.arctan_mono harg
  rw [Real.arctan_tan
    (by have hl : (0 : ℝ)≤p.zeroLower := by exact_mod_cast hl0
        nlinarith [Real.pi_pos] : -(Real.pi/2)<Real.pi*(p.zeroLower : ℝ))
    (show Real.pi*(p.zeroLower : ℝ)<Real.pi/2 by
      have hu : (p.zeroLower : ℝ) < 1/2 := by
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr hl1
      nlinarith only [hu,Real.pi_pos])] at hat
  have hv : (p.zeroLower : ℝ)≤E U p.zero.anchor p.zero.phase := by
    change _≤Real.arctan _/Real.pi
    exact (le_div_iff₀ Real.pi_pos).mpr (by nlinarith only [hat])
  have hf:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check_facts hp.zero
  have hphase : (p.zero.phase : ℝ)∈Set.Icc (0 : ℝ) (1/2) :=
    ⟨by exact_mod_cast hf.2.2.2.2.1,by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).mpr hf.2.2.2.2.2.1⟩
  have hm:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    ⟨(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hp.zero).1,(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hp.zero).2.le⟩
    (by norm_num : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hphase
  rw [←zero_anchor_eq h]
  dsimp only [DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0]
  have hm' : E U p.zero.anchor p.zero.phase≤pricedEnvelope .E U 0 p.zero.anchor := by
    simpa only [zero_mul,sub_zero] using hm
  exact hv.trans hm'

theorem zero_contains {p : Point} (h : pointCheck p=true) :
    Contains (zeroBounds p)
      (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0 (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.arc p.delta)) := by
  have hp:=point_parts h
  have hu:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_upper hp.zero
  rw [hp.tags.1,hp.tags.2.1,Rat.cast_zero,zero_anchor_eq h] at hu
  exact ⟨zero_lower h,by simpa only [zeroBounds,DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_add,hp.tags.2.1,Rat.cast_zero] using hu⟩

theorem radial_contains {p : Point} (h : pointCheck p=true) :
    Contains (radialBounds p) (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.B p.delta) ∧
    Contains p.lensRoot (Real.sqrt ((3*U)^2-(Real.sin (Real.pi*(p.delta : ℝ)))^2)) := by
  have hp:=point_parts h
  obtain ⟨_,_,hs0,_,hroot,_⟩:=hp.domain
  have hs:=checkSinPi_sound hp.sinDelta
  have hc:=checkCosPi_sound hp.cosDelta
  have hr:=Exact.Interval.sqrt hroot (subBounds_contains (pointBounds_contains ((3*upperRadiusQ)^2))
    (nonnegativePowBounds_contains hs0 hs 2))
  have hr' : Contains p.lensRoot (Real.sqrt ((3*U)^2-(Real.sin (Real.pi*(p.delta : ℝ)))^2)) := by
    simpa only [lensRadicand,U,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat] using hr
  refine ⟨?_,hr'⟩
  have hb:=scaleBounds_contains (subBounds_contains hc hr') upperRadiusQ⁻¹
  simpa only [radialBounds,DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.B,
    DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.radialLower,U,div_eq_mul_inv,Rat.cast_inv] using hb

theorem radialFirst_contains {p : Point} (h : pointCheck p=true) :
    Contains (radialFirstBounds p) (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.BFirst p.delta) := by
  have hp:=point_parts h
  have hr:=radial_contains h
  have hh:=mulBounds_contains (mulBounds_contains
    (mulBounds_contains Energy.Analytic.ChordPhaseCertificate.piBounds_contains
      (checkSinPi_sound hp.sinDelta)) hr.1)
    (positiveInvBounds_contains hp.domain.2.2.2.2.2 hr.2)
  simpa only [radialFirstBounds,DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.BFirst,radialRoot,div_eq_mul_inv] using hh

theorem factor_contains {p : Point} (h : pointCheck p=true) :
    Contains (factorBounds p) (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.factor p.delta) := by
  have hh:=subBounds_contains (pointBounds_contains 1)
    (scaleBounds_contains (subBounds_contains (radial_contains h).1
      (pointBounds_contains epsilonQ)) etaQ)
  simpa only [factorBounds,DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.factor,
    DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.eta,DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.epsilon,
    etaQ,epsilonQ,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_comm] using hh

theorem g_contains {p : Point} (h : pointCheck p=true) :
    Contains (gBounds p) (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g p.delta) := by
  simpa only [gBounds,DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g] using
    mulBounds_contains (factor_contains h) (zero_contains h)

theorem gFirst_contains {p : Point} (h : pointCheck p=true) :
    Contains (gFirstBounds p) (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.gFirst p.delta) := by
  have hp:=point_parts h
  have hn:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope_sound hp.zero
  rw [hp.tags.1,hp.tags.2.1,Rat.cast_zero,zero_anchor_eq h] at hn
  have h₁:=scaleBounds_contains
    (mulBounds_contains (radialFirst_contains h) (zero_contains h)) (-etaQ)
  have h₂:=scaleBounds_contains (mulBounds_contains (factor_contains h) hn) (-1/2)
  have hh:=addBounds_contains h₁ h₂
  have hid :
      (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.BFirst p.delta*
        DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0 (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.arc p.delta))*(-(etaQ : ℝ))+
      (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.factor p.delta*
        (-envelopeFirst .E U 0 (DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.arc p.delta)))*(-(1/2) : ℝ)=
      DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.gFirst p.delta := by
    unfold DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.gFirst
    simp only [etaQ,DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.eta,Rat.cast_div,Rat.cast_ofNat]
    ring
  change Contains (gFirstBounds p) _ at hh
  norm_num only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hh
  rw [hid] at hh
  exact hh

/-- The complete-domain analytic tangent is rounded in the safe
directions: lower derivative at the nonnegative fixed anchor, upper
derivative at the nonnegative live span.
-/
theorem g_line {p : Point} (h : pointCheck p=true) {δ : ℝ}
    (hδ : δ∈DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.domain) :
    DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g δ≤(gBounds p).hi-
      (p.delta : ℝ)*(gFirstBounds p).lo+((gFirstBounds p).hi : ℝ)*δ := by
  have ht:=DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g_le_tangent (point_delta_mem h) hδ
  have hv:=(g_contains h).2
  have hs:=gFirst_contains h
  have hδ0 : (0 : ℝ)≤δ := by
    have hlow : (1/4 : ℝ)≤δ:=hδ.1
    linarith
  have hp0 : (0 : ℝ)≤p.delta := by
    have hlow:=(point_delta_mem h).1
    linarith
  have hl:=mul_le_mul_of_nonneg_right hs.1 hp0
  have hu:=mul_le_mul_of_nonneg_right hs.2 hδ0
  nlinarith only [ht,hv,hl,hu]

theorem outside_line {p : Point} (h : pointCheck p=true) {a : ℝ}
    (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (etaQ : ℝ) a≤
      (outsideIntercept p : ℝ)-(outsideSlope p : ℝ)*a := by
  have hp:=point_parts h
  have hh:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hp.outside ha
  rw [hp.tags.2.2.1,hp.tags.2.2.2.1] at hh
  simpa only [outsideIntercept,outsideSlope,hp.tags.2.2.2.1,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] using hh

theorem point_line_bound {p : Point} (h : pointCheck p=true)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁∈DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.domain)
    (hδ₂ : δ₂∈DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.domain)
    {ι : Type*} [DecidableEq ι] (O : Finset ι) (hO : O.card=4) {a : ι→ℝ}
    (ha : ∀i∈O,a i∈physicalDomain U)
    (hout : 1-δ₁-δ₂-2*(gapCap : ℝ)≤∑i∈O,a i) :
    2*DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g δ₁+2*DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g δ₂+
      (∑i∈O,pricedEnvelope .E U (etaQ : ℝ) (a i))+2*(etaQ : ℝ)≤
      (lineIntercept p : ℝ)+(lineSlope p : ℝ)*(δ₁+δ₂) := by
  have h₁:=g_line h hδ₁
  have h₂:=g_line h hδ₂
  have ho:=Finset.sum_le_sum (fun i hi=>outside_line h (ha i hi))
  have ho' : (∑i∈O,pricedEnvelope .E U (etaQ : ℝ) (a i))≤
      4*(outsideIntercept p : ℝ)-(outsideSlope p : ℝ)*(∑i∈O,a i) := by
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hO,
      Nat.cast_ofNat,Finset.mul_sum] using ho
  have hr:=mul_le_mul_of_nonneg_left hout
    (show (0 : ℝ)≤(outsideSlope p : ℝ) by exact_mod_cast (point_parts h).outsideSlope)
  simp only [lineIntercept,lineSlope,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_one]
  nlinarith only [h₁,h₂,ho',hr]

theorem finset_bound {d : Certificate} (h : check d=true)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁∈DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.domain)
    (hδ₂ : δ₂∈DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.domain)
    {ι : Type*} [DecidableEq ι] (O : Finset ι) (hO : O.card=4) {a : ι→ℝ}
    (ha : ∀i∈O,a i∈physicalDomain U)
    (hout : 1-δ₁-δ₂-2*(gapCap : ℝ)≤∑i∈O,a i) :
    2*DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g δ₁+2*DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g δ₂+
      (∑i∈O,pricedEnvelope .E U (etaQ : ℝ) (a i))+2*(etaQ : ℝ)≤(limit : ℝ) := by
  obtain ⟨h₀,h₁,_,_,_,_,_,_,hw0,hw1,hw,hbudget⟩:=check_parts h
  have hL:=point_line_bound h₀ hδ₁ hδ₂ O hO ha hout
  have hR:=point_line_bound h₁ hδ₁ hδ₂ O hO ha hout
  have hwR0 : (0 : ℝ)≤(weight d : ℝ) := by exact_mod_cast hw0
  have hwR1 : (weight d : ℝ)≤1 := by exact_mod_cast hw1
  have hL':=mul_le_mul_of_nonneg_left hL hwR0
  have hR':=mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hwR1)
  have hw' : (weight d : ℝ)*(lineSlope d.at26 : ℝ)+
      (1-(weight d : ℝ))*(lineSlope d.at265 : ℝ)=0 := by exact_mod_cast hw
  have hb : (weight d : ℝ)*(lineIntercept d.at26 : ℝ)+
      (1-(weight d : ℝ))*(lineIntercept d.at265 : ℝ)≤(limit : ℝ) := by
    exact_mod_cast hbudget
  have hwδ := congrArg (fun x : ℝ => x * (δ₁ + δ₂)) hw'
  nlinarith only [hL',hR',hwδ,hb]

/-- Pure rational gate for the normalized radial threshold at span 1/4.
The cosine there is sqrt(2)/2; its square is used without rounding it.
-/
theorem beta_radius_gate {d : Certificate} (h : check d=true) :
    0<(betaQ : ℝ)*U ∧ 2*((betaQ : ℝ)*U)^2<1 ∧
      0<1+((betaQ : ℝ)*U)^2-(3*U)^2 ∧
      2*((betaQ : ℝ)*U)^2<(1+((betaQ : ℝ)*U)^2-(3*U)^2)^2 := by
  have hf:=(check_parts h).2.2.2.2.2.1
  have hh : (0 : ℝ)<(baseRadius : ℝ) ∧ 2*(baseRadius : ℝ)^2<1 ∧
      0<(basePower : ℝ) ∧ 2*(baseRadius : ℝ)^2<(basePower : ℝ)^2 := by
    exact_mod_cast (show (0 : ℚ)<baseRadius ∧ 2*baseRadius^2<1 ∧
      0<basePower ∧ 2*baseRadius^2<basePower^2 from
      ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1⟩)
  simpa only [baseRadius,basePower,U,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using hh

/-- The threshold is applied to the same original point as the two
anchor rods. The full lifted span fixes the cosine comparison.
-/
theorem radius_gt_beta {d : Certificate} (h : check d=true)
    {p : DiskCovering.Point} {δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2)
    (hlow : 1/4≤δ) (hhalf : δ≤1/2) : U*(betaQ : ℝ)<length p := by
  obtain ⟨hb0,hbsq,hP0,hPsq⟩:=beta_radius_gate h
  let b : ℝ := (betaQ : ℝ)*U
  let C : ℝ := Real.sqrt 2/2
  have hC0 : 0≤C := by dsimp only [C];positivity
  have hC2 : C^2=1/2 := by
    dsimp only [C]
    rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)]
    norm_num
  have hbC : b≤C := by
    apply (sq_le_sq₀ hb0.le hC0).mp
    change b^2≤C^2
    change 2*b^2<1 at hbsq
    linarith only [hbsq,hC2]
  have hc : Real.cos (Real.pi*δ)≤C := by
    have hh:=Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity : (0 : ℝ)≤Real.pi/4)
      (by nlinarith [Real.pi_pos] : Real.pi*δ≤Real.pi)
      (by nlinarith [Real.pi_pos] : Real.pi/4≤Real.pi*δ)
    simpa only [C,Real.cos_pi_div_four] using hh
  have hproduct : (2*b*C)^2=2*b^2 := by
    calc
      _=4*b^2*C^2 := by ring
      _=_ := by rw [hC2];ring
  have hlt : 2*b*C<1+b^2-(3*U)^2 := by
    apply (sq_lt_sq₀ (by positivity : (0 : ℝ)≤2*b*C) hP0.le).mp
    rw [hproduct]
    exact hPsq
  have hg : (3*U)^2<1+b^2-2*b*C := by linarith only [hlt]
  have hh:=DiskCovering.N23.Lower.Geometry.TwoAnchorRadial.radius_gt_of_quadratic hquad hb0.le hbC hc hg
  simpa only [b,mul_comm] using hh

/-- The one checked endpoint sine inequality supplies the full far-ray
linear lemma's numerical premise. Its continuous theta/B argument is
proved separately and is not replaced by this endpoint check.
-/
theorem loss_base {d : Certificate} (h : check d=true) :
    ((betaQ : ℝ)-(epsilonQ : ℝ))*Real.pi/6≤
      Real.arcsin (Real.sqrt 3*(betaQ : ℝ)/4) := by
  have hp:=check_parts h
  have hf:=hp.2.2.2.2.2.1
  have hs:=checkSinPi_sound hp.2.2.1
  have hs0 : 0≤Real.sin (Real.pi*((betaQ-epsilonQ)/6 : ℚ)) :=
    (show (0 : ℝ) ≤ d.lossSin.lo by exact_mod_cast hf.2.2.2.2.2.2.1).trans hs.1
  have hshi0 : (0 : ℝ)≤d.lossSin.hi := hs0.trans hs.2
  have hsinSq : (Real.sin (Real.pi*((betaQ-epsilonQ)/6 : ℚ)))^2≤
      (d.lossSin.hi : ℝ)^2 := (sq_le_sq₀ hs0 hshi0).mpr hs.2
  have hgate : (d.lossSin.hi : ℝ)^2≤3*(betaQ : ℝ)^2/16 := by
    exact_mod_cast hf.2.2.2.2.2.2.2
  have hx0 : 0≤Real.sqrt 3*(betaQ : ℝ)/4 := by norm_num [betaQ];positivity
  have hx2 : (Real.sqrt 3*(betaQ : ℝ)/4)^2=3*(betaQ : ℝ)^2/16 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤3)]
    norm_num
  have harg : Real.sin (Real.pi*((betaQ-epsilonQ)/6 : ℚ))≤
      Real.sqrt 3*(betaQ : ℝ)/4 := by
    apply (sq_le_sq₀ hs0 hx0).mp
    rw [hx2]
    exact hsinSq.trans hgate
  have hh:=Real.arcsin_le_arcsin harg
  have ha0 : (0 : ℝ)≤((betaQ-epsilonQ)/6 : ℚ) := by exact_mod_cast hf.2.2.2.2.1
  have ha1 : (((betaQ-epsilonQ)/6 : ℚ) : ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hf.2.2.2.2.2.1
  rw [Real.arcsin_sin
    (by nlinarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi*((betaQ-epsilonQ)/6 : ℚ))
    (by nlinarith [Real.pi_pos] : Real.pi*((betaQ-epsilonQ)/6 : ℚ)≤Real.pi/2)] at hh
  convert hh using 1
  push_cast
  ring

end
end DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate
