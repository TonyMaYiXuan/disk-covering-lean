module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity
public import DiskCovering.N23.Lower.Geometry.R1ClusterZeroEnvelope
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! One checked mixed-carrier supporting plane for the cyclic type
H,E,E,H,E,E. Four original HE incidences and two EE bounds consume
exactly two H arcs and four E arcs. The anchors are fixed in advance.
Only the anchor uses the cosine branch; the global extension uses the
complete, piecewise HE tangent theorem. No angular or arc grid occurs.
-/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierTwoGapPriceCertificate
open Root (U U_pos gapCap upperRadiusQ)

open DiskCovering.Energy.SupportCapacity Exact.Interval
open DiskCovering.Energy.SupportCapacity.TangentCertificate
open scoped BigOperators

def leftAnchor : ℚ := 1/20
def rightAnchor : ℚ := 321/5000

structure RadialPoint where
  anchor : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  root : Bounds
  deriving DecidableEq, Repr

def radicand (p : RadialPoint) : Bounds :=
  subBounds (pointBounds (upperRadiusQ^2)) (nonnegativePowBounds p.sinAnchor 2)

def radial (p : RadialPoint) : Bounds :=
  scaleBounds (subBounds p.cosAnchor p.root) upperRadiusQ⁻¹

def RadialFacts (p : RadialPoint) : Prop :=
  0<p.anchor ∧ p.anchor≤1/2 ∧ 0≤p.sinAnchor.lo ∧ p.sinAnchor.hi<upperRadiusQ ∧
    CheckSqrt (radicand p) p.root ∧ 0<p.root.lo

instance (p : RadialPoint) : Decidable (RadialFacts p) := by
  unfold RadialFacts
  infer_instance

def radialCheck (p : RadialPoint) : Bool :=
  decide (RadialFacts p) && checkSinPi p.anchor p.sinAnchor &&
    checkCosPi p.anchor p.cosAnchor

structure Certificate where
  left : RadialPoint
  right : RadialPoint
  heValue : ℚ
  normalValue : ℚ
  cosHEValue : Bounds
  sinNormalValue : Bounds
  gramRoot : Bounds
  normalRoot : Bounds
  leftSlope : Bounds
  rightSlope : Bounds
  normalSlope : Bounds
  deriving DecidableEq, Repr

def leftRadial (d : Certificate) : Bounds := radial d.left
def rightRadial (d : Certificate) : Bounds := subBounds (radial d.right) (pointBounds 1)
def cosineNumerator (d : Certificate) : Bounds :=
  subBounds (addBounds (nonnegativePowBounds (leftRadial d) 2)
    (nonnegativePowBounds (rightRadial d) 2)) (pointBounds 9)
def positiveLeft (d : Certificate) : Bounds :=
  subBounds (addBounds (pointBounds 9) (nonnegativePowBounds (leftRadial d) 2))
    (nonnegativePowBounds (rightRadial d) 2)
def positiveRight (d : Certificate) : Bounds :=
  addBounds (subBounds (pointBounds 9) (nonnegativePowBounds (leftRadial d) 2))
    (nonnegativePowBounds (rightRadial d) 2)
def cosineDenominator (d : Certificate) : Bounds :=
  scaleBounds (mulBounds (leftRadial d) (rightRadial d)) 2
def cosineBound (d : Certificate) : Bounds :=
  mulBounds (cosineNumerator d) (positiveInvBounds (cosineDenominator d))
def gramRadicand (d : Certificate) : Bounds :=
  subBounds (scaleBounds (mulBounds (nonnegativePowBounds (leftRadial d) 2)
    (nonnegativePowBounds (rightRadial d) 2)) 4)
    (nonnegativePowBounds (cosineNumerator d) 2)
def normalRadicand (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (rightRadial d) 2) (pointBounds 1)
def leftDenominator (d : Certificate) : Bounds :=
  scaleBounds (mulBounds d.left.root d.gramRoot) 2
def rightDenominator (d : Certificate) : Bounds :=
  scaleBounds (mulBounds (mulBounds d.right.root (rightRadial d)) d.gramRoot) 2
def normalDenominator (d : Certificate) : Bounds :=
  mulBounds (mulBounds d.right.root (rightRadial d)) d.normalRoot
def negativeLeft (d : Certificate) : Bounds :=
  mulBounds (mulBounds (positiveLeft d) d.left.sinAnchor)
    (positiveInvBounds (leftDenominator d))
def negativeRight (d : Certificate) : Bounds :=
  mulBounds (mulBounds (mulBounds (positiveRight d) d.right.sinAnchor) (radial d.right))
    (positiveInvBounds (rightDenominator d))
def negativeNormal (d : Certificate) : Bounds :=
  mulBounds (mulBounds d.right.sinAnchor (radial d.right))
    (positiveInvBounds (normalDenominator d))

def Encloses (outer nested : Bounds) : Prop := outer.lo≤nested.lo ∧ nested.hi≤outer.hi
instance (outer nested : Bounds) : Decidable (Encloses outer nested) := by
  unfold Encloses
  infer_instance

def heIntercept (d : Certificate) : ℚ :=
  d.heValue+d.leftSlope.hi*d.left.anchor+d.rightSlope.hi*d.right.anchor
def normalIntercept (d : Certificate) : ℚ :=
  d.normalValue+d.normalSlope.hi*d.right.anchor
def hPrice (d : Certificate) : ℚ := 2*d.leftSlope.lo
def ePrice (d : Certificate) : ℚ := d.rightSlope.lo+d.normalSlope.lo/2
def budget (d : Certificate) : ℚ :=
  4*heIntercept d+2*normalIntercept d-hPrice d*(1-8*gapCap)+
    4*(hPrice d-ePrice d)*gapCap

def Facts (d : Certificate) : Prop :=
  (d.left.anchor=leftAnchor ∧ d.right.anchor=rightAnchor) ∧
  (0≤d.heValue ∧ d.heValue≤1/2 ∧ 0≤d.normalValue ∧ d.normalValue≤1/2) ∧
  (0<(leftRadial d).lo ∧ 0<(rightRadial d).lo ∧
    0≤(cosineNumerator d).lo ∧ 0≤(positiveRight d).lo) ∧
  (CheckSqrt (gramRadicand d) d.gramRoot ∧ 0<d.gramRoot.lo ∧
    CheckSqrt (normalRadicand d) d.normalRoot ∧ 0<d.normalRoot.lo) ∧
  (0<(cosineDenominator d).lo ∧ 0<(leftDenominator d).lo ∧
    0<(rightDenominator d).lo ∧ 0<(normalDenominator d).lo) ∧
  (d.cosHEValue.hi≤(cosineBound d).lo ∧
    1/(rightRadial d).lo≤d.sinNormalValue.lo) ∧
  (Encloses d.leftSlope (negativeLeft d) ∧
    Encloses d.rightSlope (negativeRight d) ∧
    Encloses d.normalSlope (negativeNormal d)) ∧
  (0≤d.leftSlope.lo ∧ 0≤d.rightSlope.lo ∧ 0≤d.normalSlope.lo ∧
    ePrice d≤hPrice d) ∧ budget d≤999/1000

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  decide (Facts d) && radialCheck d.left && radialCheck d.right &&
    checkCosPi (2*d.heValue) d.cosHEValue &&
    checkSinPi d.normalValue d.sinNormalValue

theorem radial_parts {p : RadialPoint} (h : radialCheck p=true) :
    RadialFacts p ∧ checkSinPi p.anchor p.sinAnchor=true ∧
      checkCosPi p.anchor p.cosAnchor=true := by
  unfold radialCheck at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1,h.1.2,h.2⟩

theorem check_parts {d : Certificate} (h : check d=true) :
    Facts d ∧ radialCheck d.left=true ∧ radialCheck d.right=true ∧
      checkCosPi (2*d.heValue) d.cosHEValue=true ∧
      checkSinPi d.normalValue d.sinNormalValue=true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

noncomputable section

theorem radial_trig {p : RadialPoint} (h : radialCheck p=true) :
    Contains p.sinAnchor (Real.sin (Real.pi*(p.anchor : ℝ))) ∧
      Contains p.cosAnchor (Real.cos (Real.pi*(p.anchor : ℝ))) :=
  ⟨checkSinPi_sound (radial_parts h).2.1,checkCosPi_sound (radial_parts h).2.2⟩

theorem radial_mem {p : RadialPoint} (h : radialCheck p=true) :
    (p.anchor : ℝ)∈Set.Ioo 0 (maxArc U) := by
  obtain ⟨hp,hs,hc⟩:=radial_parts h
  obtain ⟨ha0,ha1,hs0,hsU,hroot,hr0⟩:=hp
  have haR0 : (0 : ℝ)<p.anchor := by exact_mod_cast ha0
  have haR1 : (p.anchor : ℝ)≤1/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr ha1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
    exact hcast
  have ht:=checkSinPi_sound hs
  have hsin : Real.sin (Real.pi*(p.anchor : ℝ))<U :=
    ht.2.trans_lt (by
      have hcast := (Rat.cast_lt (K:=ℝ)).mpr hsU
      norm_num only [U, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
      exact hcast)
  refine ⟨haR0,?_⟩
  by_contra! hn
  have he : Real.arcsin U≤Real.pi*(p.anchor : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mp at hn
    simpa only [maxArc,mul_comm] using hn
  have hh:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin U)
    (by nlinarith [Real.pi_pos] : Real.pi*(p.anchor : ℝ)≤Real.pi/2) he
  rw [Real.sin_arcsin (by linarith [U_pos])
    (by linarith [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter])] at hh
  linarith only [hh,hsin]

theorem radial_sound {p : RadialPoint} (h : radialCheck p=true) :
    Contains (radial p) (radialT U p.anchor) ∧
      Contains p.root (radialRoot U p.anchor) := by
  obtain ⟨hf,_,_⟩:=radial_parts h
  have ht:=radial_trig h
  have hr:=Exact.Interval.sqrt hf.2.2.2.2.1
    (subBounds_contains (pointBounds_contains (upperRadiusQ^2))
      (nonnegativePowBounds_contains hf.2.2.1 ht.1 2))
  have hr' : Contains p.root (radialRoot U p.anchor) := by
    simpa only [radicand,radialRoot,U,Rat.cast_pow] using hr
  have hh:=scaleBounds_contains (subBounds_contains ht.2 hr') upperRadiusQ⁻¹
  refine ⟨?_,hr'⟩
  simpa only [radial,radialT,outerRadius,U,div_eq_mul_inv,Rat.cast_inv] using hh

theorem endpoints_sound {d : Certificate} (h : check d=true) :
    Contains (leftRadial d) (radialT U d.left.anchor) ∧
      Contains (rightRadial d) (radialT U d.right.anchor-1) := by
  have hp:=check_parts h
  exact ⟨(radial_sound hp.2.1).1,
    by simpa only [Rat.cast_one] using!
      subBounds_contains (radial_sound hp.2.2.1).1 (pointBounds_contains 1)⟩

theorem polynomial_sound {d : Certificate} (h : check d=true) :
    Contains (cosineNumerator d)
      (DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.C (radialT U d.left.anchor) (radialT U d.right.anchor-1)) ∧
    Contains (positiveLeft d)
      (DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.P (radialT U d.left.anchor) (radialT U d.right.anchor-1)) ∧
    Contains (positiveRight d)
      (DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.Q (radialT U d.left.anchor) (radialT U d.right.anchor-1)) := by
  have hf:=(check_parts h).1
  have hr:=endpoints_sound h
  have hA:=nonnegativePowBounds_contains hf.2.2.1.1.le hr.1 2
  have hB:=nonnegativePowBounds_contains hf.2.2.1.2.1.le hr.2 2
  exact ⟨subBounds_contains (addBounds_contains hA hB) (pointBounds_contains 9),
    subBounds_contains (addBounds_contains (pointBounds_contains 9) hA) hB,
    addBounds_contains (subBounds_contains (pointBounds_contains 9) hA) hB⟩

theorem anchor_gate {d : Certificate} (h : check d=true) :
    (radialT U d.left.anchor)^2-(radialT U d.right.anchor-1)^2≤9 := by
  have hf:=(check_parts h).1
  have hq0 : (0 : ℝ)≤(positiveRight d).lo := by exact_mod_cast hf.2.2.1.2.2.2
  have hq:=hq0.trans (polynomial_sound h).2.2.1
  dsimp only [DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.Q] at hq
  linarith only [hq]

theorem roots_sound {d : Certificate} (h : check d=true) :
    Contains d.gramRoot
      (DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.gram (radialT U d.left.anchor) (radialT U d.right.anchor-1)) ∧
    Contains d.normalRoot (profileRoot 1 1 (radialT U d.right.anchor)) := by
  have hf:=(check_parts h).1
  have hr:=endpoints_sound h
  have hA:=nonnegativePowBounds_contains hf.2.2.1.1.le hr.1 2
  have hB:=nonnegativePowBounds_contains hf.2.2.1.2.1.le hr.2 2
  have hC:=nonnegativePowBounds_contains hf.2.2.1.2.2.1 (polynomial_sound h).1 2
  have hg:=Exact.Interval.sqrt hf.2.2.2.1.1
    (subBounds_contains (scaleBounds_contains (mulBounds_contains hA hB) 4) hC)
  have hn:=Exact.Interval.sqrt hf.2.2.2.1.2.2.1
    (subBounds_contains hB (pointBounds_contains 1))
  refine ⟨?_,?_⟩
  · simpa only [gramRadicand,DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.gram,DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.gramSq,
      Rat.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using hg
  · simpa only [normalRadicand,profileRoot,one_pow,Rat.cast_one] using! hn

theorem cosine_sound {d : Certificate} (h : check d=true) :
    Contains (cosineBound d)
      (((radialT U d.left.anchor)^2+(radialT U d.right.anchor-1)^2-9)/
        (2*radialT U d.left.anchor*(radialT U d.right.anchor-1))) := by
  have hf:=(check_parts h).1
  have hr:=endpoints_sound h
  have hd:=scaleBounds_contains (mulBounds_contains hr.1 hr.2) 2
  have hc:=mulBounds_contains (polynomial_sound h).1
    (positiveInvBounds_contains hf.2.2.2.2.1.1 hd)
  simpa only [cosineBound,cosineDenominator,DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.C,div_eq_mul_inv,
    Rat.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using hc

theorem values_upper {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE d.left.anchor d.right.anchor≤(d.heValue : ℝ) ∧
      pricedEnvelope .E U 0 d.right.anchor≤(d.normalValue : ℝ) := by
  obtain ⟨hf,hl,hr,hcos,hsin⟩:=check_parts h
  have ha:=radial_mem hl
  have hb:=radial_mem hr
  have haph : (d.left.anchor : ℝ)∈physicalDomain U:=⟨ha.1.le,ha.2.le⟩
  have hbph : (d.right.anchor : ℝ)∈physicalDomain U:=⟨hb.1.le,hb.2.le⟩
  have hv0 : (0 : ℝ)≤d.heValue := by exact_mod_cast hf.2.1.1
  have hv1 : (d.heValue : ℝ)≤1/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hf.2.1.2.1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
    exact hcast
  have hw0 : (0 : ℝ)≤d.normalValue := by exact_mod_cast hf.2.1.2.2.1
  have hw1 : (d.normalValue : ℝ)≤1/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hf.2.1.2.2.2
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
    exact hcast
  constructor
  · have ht:=checkCosPi_sound hcos
    have hc : Real.cos (Real.pi*(2*(d.heValue : ℝ)))≤
        ((radialT U d.left.anchor)^2+(radialT U d.right.anchor-1)^2-9)/
          (2*radialT U d.left.anchor*(radialT U d.right.anchor-1)) := by
      have hg : (d.cosHEValue.hi : ℝ)≤(cosineBound d).lo := by
        exact_mod_cast hf.2.2.2.2.2.1.1
      have hcast : Real.cos (Real.pi*(2*(d.heValue : ℝ)))≤(d.cosHEValue.hi : ℝ) := by
        simpa only [Rat.cast_mul,Rat.cast_ofNat] using! ht.2
      exact hcast.trans (hg.trans (cosine_sound h).1)
    have hh:=Real.arccos_le_arccos hc
    rw [Real.arccos_cos (by positivity : 0≤Real.pi*(2*(d.heValue : ℝ)))
      (by nlinarith only [hv1,Real.pi_pos] : Real.pi*(2*(d.heValue : ℝ))≤Real.pi)] at hh
    rw [DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE_cosine_branch haph hbph (anchor_gate h)]
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    nlinarith only [hh]
  · have ht:=checkSinPi_sound hsin
    have hb0 : (0 : ℝ)<(rightRadial d).lo := by exact_mod_cast hf.2.2.1.2.1
    have hs : (1 : ℝ)/(rightRadial d).lo≤d.sinNormalValue.lo := by
      exact_mod_cast hf.2.2.2.2.2.1.2
    have harg : 1/(radialT U d.right.anchor-1)≤
        Real.sin (Real.pi*(d.normalValue : ℝ)) :=
      (one_div_le_one_div_of_le hb0 (endpoints_sound h).2.1).trans (hs.trans ht.1)
    have hh:=Real.arcsin_le_arcsin harg
    rw [Real.arcsin_sin (by nlinarith only [hw0,Real.pi_pos])
      (by nlinarith only [hw1,Real.pi_pos])] at hh
    have he:=DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0_eq_profile hbph
    change pricedEnvelope .E U 0 d.right.anchor=_ at he
    rw [he]
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith only [hh]

private theorem negativeLeft_formula {d : Certificate} (h : check d=true) :
    -DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity.HEFirstA d.left.anchor d.right.anchor=
      DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.P (radialT U d.left.anchor) (radialT U d.right.anchor-1)*
        Real.sin (Real.pi*(d.left.anchor : ℝ))/
        (2*radialRoot U d.left.anchor*
          DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.gram (radialT U d.left.anchor) (radialT U d.right.anchor-1)) := by
  have hl:=(check_parts h).2.1
  have ha:=radial_mem hl
  have hT : radialT U d.left.anchor≠0 := by
    have ht:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
    linarith only [ht]
  have hr : radialRoot U d.left.anchor≠0 :=
    (Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ⟨ha.1.le,ha.2⟩)).ne'
  have hg : DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.gram (radialT U d.left.anchor)
      (radialT U d.right.anchor-1)≠0 := by
    have hf:=(check_parts h).1
    have hlo : (0 : ℝ)<d.gramRoot.lo := by exact_mod_cast hf.2.2.2.1.2.1
    exact (hlo.trans_le (roots_sound h).1.1).ne'
  rw [DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity.HEFirstA_cosine (anchor_gate h)]
  unfold radialFirst
  field_simp [Real.pi_ne_zero,hT,hr,hg]

private theorem negativeRight_formula {d : Certificate} (h : check d=true) :
    -DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity.HEFirstB d.left.anchor d.right.anchor=
      DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.Q (radialT U d.left.anchor) (radialT U d.right.anchor-1)*
        Real.sin (Real.pi*(d.right.anchor : ℝ))*radialT U d.right.anchor/
        (2*radialRoot U d.right.anchor*(radialT U d.right.anchor-1)*
          DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.gram (radialT U d.left.anchor) (radialT U d.right.anchor-1)) := by
  have hb:=radial_mem (check_parts h).2.2.1
  have hr : radialRoot U d.right.anchor≠0 :=
    (Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ⟨hb.1.le,hb.2⟩)).ne'
  have hB : radialT U d.right.anchor-1≠0 := by
    have ht:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨hb.1.le,hb.2.le⟩).2.2.1
    linarith only [ht]
  have hg : DiskCovering.N23.Lower.Geometry.MixedCarrierHessian.gram (radialT U d.left.anchor)
      (radialT U d.right.anchor-1)≠0 := by
    have hf:=(check_parts h).1
    have hlo : (0 : ℝ)<d.gramRoot.lo := by exact_mod_cast hf.2.2.2.1.2.1
    exact (hlo.trans_le (roots_sound h).1.1).ne'
  rw [DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity.HEFirstB_cosine (anchor_gate h)]
  unfold radialFirst
  field_simp [Real.pi_ne_zero,hr,hB,hg]

theorem slopes_sound {d : Certificate} (h : check d=true) :
    Contains d.leftSlope (-DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity.HEFirstA d.left.anchor d.right.anchor) ∧
    Contains d.rightSlope (-DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity.HEFirstB d.left.anchor d.right.anchor) ∧
    Contains d.normalSlope (-envelopeFirst .E U 0 d.right.anchor) := by
  obtain ⟨hf,hl,hr,_,_⟩:=check_parts h
  have hL:=radial_sound hl
  have hR:=radial_sound hr
  have hv:=endpoints_sound h
  have hsL:=(radial_trig hl).1
  have hsR:=(radial_trig hr).1
  have hp:=polynomial_sound h
  have ht:=roots_sound h
  have hld:=scaleBounds_contains (mulBounds_contains hL.2 ht.1) 2
  have hrd:=scaleBounds_contains (mulBounds_contains (mulBounds_contains hR.2 hv.2) ht.1) 2
  have hnd:=mulBounds_contains (mulBounds_contains hR.2 hv.2) ht.2
  have hnl:=mulBounds_contains (mulBounds_contains hp.2.1 hsL)
    (positiveInvBounds_contains hf.2.2.2.2.1.2.1 hld)
  have hnr:=mulBounds_contains (mulBounds_contains (mulBounds_contains hp.2.2 hsR) hR.1)
    (positiveInvBounds_contains hf.2.2.2.2.1.2.2.1 hrd)
  have hnn:=mulBounds_contains (mulBounds_contains hsR hR.1)
    (positiveInvBounds_contains hf.2.2.2.2.1.2.2.2 hnd)
  have widen {a b : Bounds} {x : ℝ} (hab : Encloses a b) (hx : Contains b x) :
      Contains a x :=
    ⟨(show (a.lo : ℝ)≤b.lo by exact_mod_cast hab.1).trans hx.1,
      hx.2.trans (show (b.hi : ℝ)≤a.hi by exact_mod_cast hab.2)⟩
  refine ⟨widen hf.2.2.2.2.2.2.1.1 ?_,
    widen hf.2.2.2.2.2.2.1.2.1 ?_,widen hf.2.2.2.2.2.2.1.2.2 ?_⟩
  · rw [negativeLeft_formula h]
    simpa only [negativeLeft,leftDenominator,Rat.cast_ofNat,div_eq_mul_inv,
      mul_comm,mul_left_comm,mul_assoc] using hnl
  · rw [negativeRight_formula h]
    simpa only [negativeRight,rightDenominator,Rat.cast_ofNat,div_eq_mul_inv,
      mul_comm,mul_left_comm,mul_assoc] using hnr
  · have hb:=radial_mem hr
    rw [DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0_first_formula ⟨hb.1.le,hb.2⟩]
    simpa only [negativeNormal,normalDenominator,div_eq_mul_inv,
      mul_comm,mul_left_comm,mul_assoc] using hnn

theorem he_line {d : Certificate} (h : check d=true) {a b : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE a b≤(heIntercept d : ℝ)-
      (d.leftSlope.lo : ℝ)*a-(d.rightSlope.lo : ℝ)*b := by
  have hp:=check_parts h
  have hal:=radial_mem hp.2.1
  have hbr:=radial_mem hp.2.2.1
  have ht:=DiskCovering.N23.Lower.Geometry.MixedCarrierConcavity.HE_le_tangent hal hbr ha hb
  have hv:=(values_upper h).1
  have hs:=slopes_sound h
  have h₁:=mul_le_mul_of_nonneg_right hs.1.2 hal.1.le
  have h₂:=mul_le_mul_of_nonneg_right hs.2.1.2 hbr.1.le
  have h₃:=mul_le_mul_of_nonneg_right hs.1.1 ha.1
  have h₄:=mul_le_mul_of_nonneg_right hs.2.1.1 hb.1
  norm_num only [heIntercept,Rat.cast_add,Rat.cast_mul]
  nlinarith only [ht,hv,h₁,h₂,h₃,h₄]

theorem normal_line {d : Certificate} (h : check d=true) {b : ℝ}
    (hb : b∈physicalDomain U) :
    pricedEnvelope .E U 0 b≤(normalIntercept d : ℝ)-(d.normalSlope.lo : ℝ)*b := by
  have hbr:=radial_mem (check_parts h).2.2.1
  have ht:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) ⟨hbr.1.le,hbr.2⟩ hb
  have hv:=(values_upper h).2
  have hs:=(slopes_sound h).2.2
  have h₁:=mul_le_mul_of_nonneg_right hs.2 hbr.1.le
  have h₂:=mul_le_mul_of_nonneg_right hs.1 hb.1
  norm_num only [normalIntercept,Rat.cast_add,Rat.cast_mul]
  nlinarith only [ht,hv,h₁,h₂]

/-- The cyclic order is H0,E0,E1,H1,E2,E3. Each H occurs twice
in the HE sum and each E once. The two actual EE edges are represented
only by their proved half-profile upper bounds. -/
def capacity (x : Fin 2→ℝ) (b : Fin 4→ℝ) : ℝ :=
  DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 0) (b 0)+DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 1) (b 1)+
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 1) (b 2)+DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (x 0) (b 3)+
      (∑ i,pricedEnvelope .E U 0 (b i))/2

theorem sum_lines {d : Certificate} (h : check d=true)
    {x : Fin 2→ℝ} {b : Fin 4→ℝ}
    (hx : ∀i,x i∈physicalDomain U) (hb : ∀i,b i∈physicalDomain U) :
    capacity x b≤4*(heIntercept d : ℝ)+2*(normalIntercept d : ℝ)-
      (hPrice d : ℝ)*(∑i,x i)-(ePrice d : ℝ)*(∑i,b i) := by
  have h₀:=he_line h (hx 0) (hb 0)
  have h₁:=he_line h (hx 1) (hb 1)
  have h₂:=he_line h (hx 1) (hb 2)
  have h₃:=he_line h (hx 0) (hb 3)
  have hn:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 4)))=>normal_line h (hb i))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum] at hn
  unfold capacity
  norm_num [hPrice,ePrice,Fin.sum_univ_succ] at hn ⊢
  nlinarith only [h₀,h₁,h₂,h₃,hn]

theorem sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {x : Fin 2→ℝ} {b : Fin 4→ℝ}
    (hx : ∀i,x i∈physicalDomain U) (hb : ∀i,b i∈physicalDomain U)
    (hresource : 1-8*(gapCap : ℝ)≤(∑i,x i)+(∑i,b i)) :
    capacity x b≤999/1000 := by
  have hf:=(check_parts h).1
  have hq0 : (0 : ℝ)≤hPrice d := by
    have hq : (0 : ℚ)≤hPrice d := by
      unfold hPrice
      exact mul_nonneg (by norm_num) hf.2.2.2.2.2.2.2.1.1
    exact_mod_cast hq
  have hqs : (ePrice d : ℝ)≤hPrice d := by
    exact_mod_cast hf.2.2.2.2.2.2.2.1.2.2.2
  have hbA : (∑i,b i)≤4*(gapCap : ℝ) := by
    have hs:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 4)))=>
      (hb i).2.trans hA)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using! hs
  have hmass:=mul_le_mul_of_nonneg_left hresource hq0
  have hpad:=mul_le_mul_of_nonneg_left hbA (sub_nonneg.mpr hqs)
  have hline:=sum_lines h hx hb
  have hbudget : (budget d : ℝ)≤999/1000 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hf.2.2.2.2.2.2.2.2
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_divInt, Rat.cast_intCast, Rat.cast_neg] at hcast ⊢
    exact hcast
  unfold budget at hbudget
  push_cast at hbudget
  nlinarith only [hline,hmass,hpad,hbudget]

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierTwoGapPriceCertificate
