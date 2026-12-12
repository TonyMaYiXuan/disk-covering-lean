module

public import DiskCovering.N25.Lower.Energy.RadialLens
public import DiskCovering.Energy.Analytic.ChordPhaseTangent
public import DiskCovering.Exact.Interval.HighPrecisionTrig



@[expose] public section

/-!
Pure rational certificates for full-domain radial supporting planes.  The
original intercept and two prices are checked without modification.  A
rectangle pays for both slope errors on the complete physical arc/turn
box; this is not a sampled geometric assertion.
-/

namespace DiskCovering.N25.Lower.Energy.RadialPlane

open Exact.Interval DiskCovering.Energy.SupportCapacity

structure Certificate where
  anchor : ℚ
  turnAnchor : ℚ
  intercept : ℚ
  arcPrice : ℚ
  turnPrice : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  radialRoot : Bounds
  sinTurn : Bounds
  cosTurn : Bounds
  lensRoot : Bounds
  deriving Repr,DecidableEq

def radialRadicand (u : ℚ) (d : Certificate) : Bounds :=
  subBounds (pointBounds (u^2)) (nonnegativePowBounds d.sinAnchor 2)
def radialTBox (u : ℚ) (d : Certificate) : Bounds :=
  scaleBounds (subBounds d.cosAnchor d.radialRoot) u⁻¹
def radiusBox (u : ℚ) (d : Certificate) : Bounds :=
  subBounds (radialTBox u d) (pointBounds 1)
def lensRadicand (u : ℚ) (d : Certificate) : Bounds :=
  subBounds (pointBounds 1)
    (mulBounds (nonnegativePowBounds (radiusBox u d) 2)
      (nonnegativePowBounds d.sinTurn 2))
def valueBox (u : ℚ) (d : Certificate) : Bounds :=
  subBounds (mulBounds (radiusBox u d) d.cosTurn) d.lensRoot
def radialFirstBox (u : ℚ) (d : Certificate) : Bounds :=
  mulBounds
    (mulBounds (mulBounds Exact.Interval.HighPrecisionTrig.piBounds d.sinAnchor) (radialTBox u d))
    (positiveInvBounds d.radialRoot)
def lensRadialBox (u : ℚ) (d : Certificate) : Bounds :=
  addBounds d.cosTurn
    (mulBounds (mulBounds (radiusBox u d) (nonnegativePowBounds d.sinTurn 2))
      (positiveInvBounds d.lensRoot))
def arcSlopeBox (u : ℚ) (d : Certificate) : Bounds :=
  mulBounds (lensRadialBox u d) (radialFirstBox u d)
def lensAngularBox (u : ℚ) (d : Certificate) : Bounds :=
  addBounds (negBounds (mulBounds (radiusBox u d) d.sinTurn))
    (mulBounds
      (mulBounds (mulBounds (nonnegativePowBounds (radiusBox u d) 2) d.sinTurn) d.cosTurn)
      (positiveInvBounds d.lensRoot))
def turnSlopeBox (u : ℚ) (d : Certificate) : Bounds :=
  scaleBounds (mulBounds Exact.Interval.HighPrecisionTrig.piBounds (lensAngularBox u d)) 2
def arcError (u A : ℚ) (d : Certificate) : Bounds :=
  mulBounds (subBounds (arcSlopeBox u d) (pointBounds d.arcPrice))
    ⟨-d.anchor,A-d.anchor⟩
def turnError (u B : ℚ) (d : Certificate) : Bounds :=
  mulBounds (subBounds (turnSlopeBox u d) (pointBounds d.turnPrice))
    ⟨-B-d.turnAnchor,B-d.turnAnchor⟩

def Facts (u A B : ℚ) (d : Certificate) : Prop :=
  0<u ∧ 0≤d.anchor ∧ d.anchor≤1/2 ∧
  0≤d.turnAnchor ∧ d.turnAnchor<1/4 ∧
  0≤d.sinAnchor.lo ∧ d.sinAnchor.hi<u ∧
  CheckSqrt (radialRadicand u d) d.radialRoot ∧ 0<d.radialRoot.lo ∧
  1<(radiusBox u d).lo ∧ 0≤d.sinTurn.lo ∧
  0<(lensRadicand u d).lo ∧ CheckSqrt (lensRadicand u d) d.lensRoot ∧
  0<d.lensRoot.lo ∧
  d.intercept+d.arcPrice*d.anchor+d.turnPrice*d.turnAnchor≤
    (valueBox u d).lo+(arcError u A d).lo+(turnError u B d).lo

instance (u A B : ℚ) (d : Certificate) : Decidable (Facts u A B d) := by
  unfold Facts
  infer_instance

def check (u A B : ℚ) (d : Certificate) : Bool :=
  (((decide (Facts u A B d) && Exact.Interval.HighPrecisionTrig.checkSinPi d.anchor d.sinAnchor) &&
    Exact.Interval.HighPrecisionTrig.checkCosPi d.anchor d.cosAnchor) &&
    Exact.Interval.HighPrecisionTrig.checkSinPi (2*d.turnAnchor) d.sinTurn) &&
    Exact.Interval.HighPrecisionTrig.checkCosPi (2*d.turnAnchor) d.cosTurn

theorem check_parts {u A B : ℚ} {d : Certificate} (h : check u A B d=true) :
    Facts u A B d ∧ Exact.Interval.HighPrecisionTrig.checkSinPi d.anchor d.sinAnchor=true ∧
      Exact.Interval.HighPrecisionTrig.checkCosPi d.anchor d.cosAnchor=true ∧
      Exact.Interval.HighPrecisionTrig.checkSinPi (2*d.turnAnchor) d.sinTurn=true ∧
      Exact.Interval.HighPrecisionTrig.checkCosPi (2*d.turnAnchor) d.cosTurn=true := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

noncomputable section

theorem trigs {u A B : ℚ} {d : Certificate} (h : check u A B d=true) :
    Contains d.sinAnchor (Real.sin (Real.pi*(d.anchor:ℝ))) ∧
    Contains d.cosAnchor (Real.cos (Real.pi*(d.anchor:ℝ))) ∧
    Contains d.sinTurn (Real.sin (2*Real.pi*(d.turnAnchor:ℝ))) ∧
    Contains d.cosTurn (Real.cos (2*Real.pi*(d.turnAnchor:ℝ))) := by
  have hh:=check_parts h
  refine ⟨Exact.Interval.HighPrecisionTrig.checkSinPi_sound hh.2.1,
    Exact.Interval.HighPrecisionTrig.checkCosPi_sound hh.2.2.1,?_,?_⟩
  · convert Exact.Interval.HighPrecisionTrig.checkSinPi_sound hh.2.2.2.1 using 2; push_cast; ring
  · convert Exact.Interval.HighPrecisionTrig.checkCosPi_sound hh.2.2.2.2 using 2; push_cast; ring

theorem radial_contains {u A B : ℚ} {d : Certificate} (h : check u A B d=true) :
    Contains d.radialRoot (DiskCovering.Energy.SupportCapacity.radialRoot u d.anchor) ∧
      Contains (radialTBox u d) (radialT u d.anchor) ∧
      Contains (radiusBox u d) (radialT u d.anchor-1) := by
  obtain ⟨hu,ha0,ha1,hg0,hg1,hs0,hsu,hr,hrest⟩:=(check_parts h).1
  have ht:=trigs h
  have harg:=subBounds_contains (pointBounds_contains (u^2))
    (nonnegativePowBounds_contains hs0 ht.1 2)
  have hroot : Contains d.radialRoot (DiskCovering.Energy.SupportCapacity.radialRoot u d.anchor) := by
    apply Exact.Interval.sqrt hr
    simpa [radialRadicand,DiskCovering.Energy.SupportCapacity.radialRoot] using harg
  have hT : Contains (radialTBox u d) (radialT u d.anchor) := by
    have hh:=scaleBounds_contains (subBounds_contains ht.2.1 hroot) u⁻¹
    simpa [radialTBox,radialT,outerRadius,div_eq_mul_inv] using hh
  refine ⟨hroot,hT,?_⟩
  simpa [radiusBox] using subBounds_contains hT (pointBounds_contains 1)

theorem lens_contains {u A B : ℚ} {d : Certificate} (h : check u A B d=true) :
    Contains (lensRadicand u d)
      (1-(radialT u d.anchor-1)^2*(Real.sin (2*Real.pi*(d.turnAnchor:ℝ)))^2) ∧
    Contains d.lensRoot (DiskCovering.N25.Lower.Energy.RadialLens.root (radialT u d.anchor-1) (2*Real.pi*d.turnAnchor)) ∧
    Contains (valueBox u d) (DiskCovering.N25.Lower.Energy.RadialLens.obstruction u d.anchor d.turnAnchor) := by
  obtain ⟨hu,ha0,ha1,hg0,hg1,hs0,hsu,hr,hr0,hR,hsG,hV,hv,hv0,hline⟩:=
    (check_parts h).1
  have ht:=trigs h
  have hrad:=radial_contains h
  have harg : Contains (lensRadicand u d)
      (1-(radialT u d.anchor-1)^2*(Real.sin (2*Real.pi*(d.turnAnchor:ℝ)))^2) := by
    simpa [lensRadicand] using subBounds_contains (pointBounds_contains (1 : ℚ))
      (mulBounds_contains
        (nonnegativePowBounds_contains (by linarith : 0≤(radiusBox u d).lo) hrad.2.2 2)
        (nonnegativePowBounds_contains hsG ht.2.2.1 2))
  have hroot : Contains d.lensRoot
      (DiskCovering.N25.Lower.Energy.RadialLens.root (radialT u d.anchor-1) (2*Real.pi*d.turnAnchor)) :=
    Exact.Interval.sqrt hv harg
  exact ⟨harg,hroot,subBounds_contains (mulBounds_contains hrad.2.2 ht.2.2.2) hroot⟩

theorem anchor_mem {u A B : ℚ} {d : Certificate}
    (h : check u A B d=true) (hbound : 17*(u:ℝ)^2≤1) :
    DiskCovering.N25.Lower.Energy.RadialLens.Anchor u d.anchor d.turnAnchor := by
  obtain ⟨hu,ha0,ha1,hg0,hg1,hs0,hsu,hr,hr0,hR,hsG,hV,hv,hv0,hline⟩:=
    (check_parts h).1
  have huR : (0:ℝ)<u := by exact_mod_cast hu
  have ha0R : (0:ℝ)≤d.anchor := by exact_mod_cast ha0
  have ha1R : (d.anchor:ℝ)≤1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr ha1
  have hg0R : (0:ℝ)≤d.turnAnchor := by exact_mod_cast hg0
  have hg1R : (d.turnAnchor:ℝ)<1/4 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hg1
  have hs:=(trigs h).1
  have hsin : Real.sin (Real.pi*(d.anchor:ℝ))<(u:ℝ) :=
    hs.2.trans_lt (by exact_mod_cast hsu)
  have ha : (d.anchor:ℝ)<maxArc u := by
    by_contra hn
    have hle : Real.arcsin (u:ℝ)≤Real.pi*(d.anchor:ℝ) := by
      have hh:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) Real.pi_pos.le
      simpa [maxArc,div_eq_mul_inv,Real.pi_ne_zero,mul_assoc,mul_comm,mul_left_comm] using hh
    have hh:=Real.sin_le_sin_of_le_of_le_pi_div_two
      (Real.neg_pi_div_two_le_arcsin (u:ℝ))
      (show Real.pi*(d.anchor:ℝ)≤Real.pi/2 by nlinarith [Real.pi_pos]) hle
    rw [Real.sin_arcsin (by linarith : -1≤(u:ℝ)) (radius_lt_one huR hbound).le] at hh
    linarith
  let R : ℝ:=radialT u d.anchor-1
  let γ : ℝ:=2*Real.pi*d.turnAnchor
  have hR' : 1<R := (show (1:ℝ)<((radiusBox u d).lo:ℝ) by exact_mod_cast hR).trans_le
    (radial_contains h).2.2.1
  have hγ0 : 0≤γ := by dsimp [γ]; positivity
  have hγ1 : γ<Real.pi/2 := by dsimp [γ]; nlinarith [Real.pi_pos]
  have hsγ : 0≤Real.sin γ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hγ0 (by linarith [Real.pi_pos])
  have hv' : 0<1-R^2*(Real.sin γ)^2 :=
    (show (0:ℝ)<((lensRadicand u d).lo:ℝ) by exact_mod_cast hV).trans_le
      (lens_contains h).1.1
  have hprod : R*Real.sin γ<1 := by
    have hh : 0≤R*Real.sin γ := mul_nonneg (by linarith) hsγ
    nlinarith
  have hsmall : Real.sin γ<1/R :=
    (lt_div_iff₀ (by linarith : 0<R)).mpr (by nlinarith)
  have hγ : γ<Real.arcsin (1/R) := by
    by_contra hn
    have hh:=Real.sin_le_sin_of_le_of_le_pi_div_two
      (Real.neg_pi_div_two_le_arcsin (1/R)) hγ1.le (le_of_not_gt hn)
    rw [Real.sin_arcsin (by have := (DiskCovering.N25.Lower.Energy.RadialLens.reciprocal_mem hR').1; linarith)
      (DiskCovering.N25.Lower.Energy.RadialLens.reciprocal_mem hR').2.le] at hh
    linarith
  refine ⟨⟨ha0R,ha⟩,?_⟩
  change |γ|<Real.arcsin (1/R)
  rwa [abs_of_nonneg hγ0]

theorem slope_contains {u A B : ℚ} {d : Certificate}
    (h : check u A B d=true) :
    Contains (arcSlopeBox u d) (DiskCovering.N25.Lower.Energy.RadialLens.arcSlope u d.anchor d.turnAnchor) ∧
      Contains (turnSlopeBox u d) (DiskCovering.N25.Lower.Energy.RadialLens.turnSlope u d.anchor d.turnAnchor) := by
  obtain ⟨hu,ha0,ha1,hg0,hg1,hs0,hsu,hr,hr0,hR,hsG,hV,hv,hv0,hline⟩:=
    (check_parts h).1
  have ht:=trigs h
  have hrad:=radial_contains h
  have hlens:=lens_contains h
  have hiA:=positiveInvBounds_contains hr0 hrad.1
  have hiV:=positiveInvBounds_contains hv0 hlens.2.1
  have hpi:=Exact.Interval.HighPrecisionTrig.piBounds_contains
  have hTprime : Contains (radialFirstBox u d) (radialFirst u d.anchor) := by
    have hh:=mulBounds_contains
      (mulBounds_contains (mulBounds_contains hpi ht.1) hrad.2.1) hiA
    simpa [radialFirstBox,radialFirst,div_eq_mul_inv,mul_assoc] using hh
  have hRprime : Contains (lensRadialBox u d)
      (DiskCovering.N25.Lower.Energy.RadialLens.radial (radialT u d.anchor-1) (2*Real.pi*d.turnAnchor)) := by
    have hh:=addBounds_contains ht.2.2.2
      (mulBounds_contains
        (mulBounds_contains hrad.2.2 (nonnegativePowBounds_contains hsG ht.2.2.1 2)) hiV)
    simpa [lensRadialBox,DiskCovering.N25.Lower.Energy.RadialLens.radial,div_eq_mul_inv] using hh
  have hgprime : Contains (lensAngularBox u d)
      (DiskCovering.N25.Lower.Energy.RadialLens.angular (radialT u d.anchor-1) (2*Real.pi*d.turnAnchor)) := by
    have hh:=addBounds_contains (negBounds_contains (mulBounds_contains hrad.2.2 ht.2.2.1))
      (mulBounds_contains
        (mulBounds_contains
          (mulBounds_contains
            (nonnegativePowBounds_contains (by linarith : 0≤(radiusBox u d).lo) hrad.2.2 2)
            ht.2.2.1) ht.2.2.2) hiV)
    change Contains (lensAngularBox u d) _
    rw [show DiskCovering.N25.Lower.Energy.RadialLens.angular (radialT u d.anchor-1) (2*Real.pi*d.turnAnchor)=
        -((radialT u d.anchor-1)*Real.sin (2*Real.pi*d.turnAnchor))+
          (radialT u d.anchor-1)^2*Real.sin (2*Real.pi*d.turnAnchor)*
            Real.cos (2*Real.pi*d.turnAnchor)*
            (DiskCovering.N25.Lower.Energy.RadialLens.root (radialT u d.anchor-1) (2*Real.pi*d.turnAnchor))⁻¹ by
      unfold DiskCovering.N25.Lower.Energy.RadialLens.angular; ring]
    exact hh
  constructor
  · exact mulBounds_contains hRprime hTprime
  · simpa [turnSlopeBox,DiskCovering.N25.Lower.Energy.RadialLens.turnSlope,mul_assoc,mul_comm,mul_left_comm] using
      scaleBounds_contains (mulBounds_contains hpi hgprime) (2:ℚ)

/-- The exact original rational plane holds on the whole physical domain
inside the stated arc/turn rectangle, including its singular boundaries. -/
theorem sound {u A B : ℚ} {d : Certificate}
    (h : check u A B d=true) (hbound : 17*(u:ℝ)^2≤1)
    (hArc : maxArc (u:ℝ)≤(A:ℝ)) {a g : ℝ}
    (hphysical : DiskCovering.N25.Lower.Energy.RadialLens.Physical u a g) (hg : |g|≤(B:ℝ)) :
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*a+(d.turnPrice:ℝ)*g≤
      DiskCovering.N25.Lower.Energy.RadialLens.obstruction u a g := by
  obtain ⟨hu,ha0,ha1,hg0,hg1,hs0,hsu,hr,hr0,hR,hsG,hV,hv,hv0,hline⟩:=
    (check_parts h).1
  have huR : (0:ℝ)<u := by exact_mod_cast hu
  have ht:=DiskCovering.N25.Lower.Energy.RadialLens.tangent_le huR hbound (anchor_mem h hbound) hphysical
  have hv:=(lens_contains h).2.2
  have hs:=slope_contains h
  have had : Contains ⟨-d.anchor,A-d.anchor⟩ (a-(d.anchor:ℝ)) := by
    constructor <;> push_cast <;> linarith [hphysical.1.1,hphysical.1.2,hArc]
  have hgd : Contains ⟨-B-d.turnAnchor,B-d.turnAnchor⟩ (g-(d.turnAnchor:ℝ)) := by
    have hh:=abs_le.mp hg
    constructor <;> push_cast <;> linarith [hh.1,hh.2]
  have heA:=(mulBounds_contains
    (subBounds_contains hs.1 (pointBounds_contains d.arcPrice)) had).1
  have heG:=(mulBounds_contains
    (subBounds_contains hs.2 (pointBounds_contains d.turnPrice)) hgd).1
  change ((arcError u A d).lo:ℝ)≤
    (DiskCovering.N25.Lower.Energy.RadialLens.arcSlope u d.anchor d.turnAnchor-(d.arcPrice:ℝ))*(a-(d.anchor:ℝ)) at heA
  change ((turnError u B d).lo:ℝ)≤
    (DiskCovering.N25.Lower.Energy.RadialLens.turnSlope u d.anchor d.turnAnchor-(d.turnPrice:ℝ))*(g-(d.turnAnchor:ℝ)) at heG
  have hl : (d.intercept:ℝ)+(d.arcPrice:ℝ)*(d.anchor:ℝ)+
      (d.turnPrice:ℝ)*(d.turnAnchor:ℝ)≤
      ((valueBox u d).lo:ℝ)+((arcError u A d).lo:ℝ)+((turnError u B d).lo:ℝ) := by
    exact_mod_cast hline
  nlinarith [hv.1]

theorem obstruction_zero (u a : ℝ) : DiskCovering.N25.Lower.Energy.RadialLens.obstruction u a 0=radialT u a-2 := by
  unfold DiskCovering.N25.Lower.Energy.RadialLens.obstruction DiskCovering.N25.Lower.Energy.RadialLens.value DiskCovering.N25.Lower.Energy.RadialLens.root
  norm_num
  ring

theorem profile_lower {u A B : ℚ} {d : Certificate}
    (h : check u A B d=true) (hbound : 17*(u:ℝ)^2≤1)
    (hArc : maxArc (u:ℝ)≤(A:ℝ)) (hB : (0:ℚ)≤B)
    {a : ℝ} (ha : a∈physicalDomain u) :
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*a+2≤radialT u a := by
  have hu : (0:ℝ)<u := by exact_mod_cast (check_parts h).1.1
  have hT:=(radial_bounds hu hbound ha).2.2.2.2
  have hTpos : 0<radialT u a-1 := by linarith
  have hr : 0≤Real.arcsin (1/(radialT u a-1)) := by
    have hh:=Real.arcsin_le_arcsin (div_nonneg zero_le_one hTpos.le)
    simpa only [Real.arcsin_zero] using hh
  have hp : DiskCovering.N25.Lower.Energy.RadialLens.Physical u a 0 := ⟨ha,by simpa using hr⟩
  have hg : |(0:ℝ)|≤(B:ℝ) := by norm_num; exact_mod_cast hB
  have hh:=sound h hbound hArc hp hg
  rw [obstruction_zero] at hh
  nlinarith


end
end DiskCovering.N25.Lower.Energy.RadialPlane
