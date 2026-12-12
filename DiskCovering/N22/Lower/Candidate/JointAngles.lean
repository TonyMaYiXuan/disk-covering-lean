module

public import Mathlib.Data.Nat.Dist
meta import Mathlib.Data.Nat.Dist

public import DiskCovering.N22.Lower.Candidate.JointIntervals
public import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.N22.Lower.Candidate.JointIntervals
meta import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-!
The actual alternating anchor phase and all twelve complete-angle remainder
coefficients.  beta is the angle of the same polynomial anchor already used
by the upper cover.  The finite checks use the shared rational Taylor kernel.
-/

namespace DiskCovering.N22.Lower.Candidate.Joint.Angles
open Root (anchors angleRotation cosHalf cosHalf_sq_gt cosine_bounds denominator halfAngle halfAngle_unit orbit radius_lt_one radius_pos radius_sq_mul_denominator sinHalf sinHalf_pos)
open Geometry.Basic (Rotation sqNorm)
open scoped BigOperators
open Exact.Interval
open DiskCovering.N22.Lower.Energy.CosineIntegralRemainder

def cosBounds (q : ℚ) : Bounds :=
  ⟨(Exact.Interval.RationalTrig.cosTurnBounds (q/2)).1,(Exact.Interval.RationalTrig.cosTurnBounds (q/2)).2⟩
def sinBounds (q : ℚ) : Bounds :=
  ⟨(Exact.Interval.RationalTrig.sinTurnBounds (q/2)).1,(Exact.Interval.RationalTrig.sinTurnBounds (q/2)).2⟩

theorem cosBounds_contains (q : ℚ) (hq : 0≤q ∧ q≤1) :
    Contains (cosBounds q) (Real.cos (Real.pi*(q:ℝ))) := by
  have h := Exact.Interval.RationalTrig.cosTurn_enclosed (q/2) (by constructor <;> linarith [hq.1,hq.2])
  have he : 2*Real.pi*((q/2:ℚ):ℝ)=Real.pi*(q:ℝ) := by push_cast; ring
  rw [he] at h
  exact h

theorem sinBounds_contains (q : ℚ) (hq : 0≤q ∧ q≤1) :
    Contains (sinBounds q) (Real.sin (Real.pi*(q:ℝ))) := by
  have h := Exact.Interval.RationalTrig.sinTurn_enclosed (q/2) (by constructor <;> linarith [hq.1,hq.2])
  have he : 2*Real.pi*((q/2:ℚ):ℝ)=Real.pi*(q:ℝ) := by push_cast; ring
  rw [he] at h
  exact h

def denominatorBounds : Bounds := addBounds
  (subBounds (mulBounds (pointBounds 32) (mulBounds DiskCovering.N22.Lower.Candidate.Joint.Intervals.square DiskCovering.N22.Lower.Candidate.Joint.Intervals.square))
    (mulBounds (pointBounds 8) DiskCovering.N22.Lower.Candidate.Joint.Intervals.square)) (pointBounds 1)

def sqrtBounds : Bounds :=
  ⟨987161140799703251154511/250000000000000000000000,
    1974322281599406502377419/500000000000000000000000⟩

def radiusBounds : Bounds := DiskCovering.N22.Lower.Candidate.Joint.Intervals.inverse sqrtBounds
def anchorXBounds : Bounds := mulBounds radiusBounds
  (mulBounds DiskCovering.N22.Lower.Candidate.Joint.Intervals.cosine (addBounds (pointBounds 1) DiskCovering.N22.Lower.Candidate.Joint.Intervals.fourX))

set_option maxHeartbeats 0 in
theorem anchor_checks :
    CheckSqrt denominatorBounds sqrtBounds ∧ 0<sqrtBounds.lo ∧
    0≤DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo ∧ DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo≤DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi ∧ DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi≤1 ∧
    (cosBounds DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi).hi≤anchorXBounds.lo ∧
    anchorXBounds.hi≤(cosBounds DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo).lo ∧
    radiusBounds.hi<(sinBounds DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap).lo := by
  decide +kernel

theorem denominatorBounds_contains : Contains denominatorBounds denominator := by
  have h := addBounds_contains
    (subBounds_contains
      (mulBounds_contains (pointBounds_contains 32)
        (mulBounds_contains DiskCovering.N22.Lower.Candidate.Joint.Intervals.square_contains DiskCovering.N22.Lower.Candidate.Joint.Intervals.square_contains))
      (mulBounds_contains (pointBounds_contains 8) DiskCovering.N22.Lower.Candidate.Joint.Intervals.square_contains))
    (pointBounds_contains 1)
  change Contains denominatorBounds _ at h
  convert h using 1
  dsimp [denominator,x]
  push_cast
  ring

theorem radiusBounds_contains : Contains radiusBounds radius := by
  have h := Exact.Interval.sqrt anchor_checks.1 denominatorBounds_contains
  have hi := DiskCovering.N22.Lower.Candidate.Joint.Intervals.inverse_contains anchor_checks.2.1 h
  simpa [radius, Root.radius,one_div,radiusBounds] using hi

noncomputable def baseAnchor : Point := Root.Construction.anchor cosHalf sinHalf radius
noncomputable def beta : ℝ := Real.arccos baseAnchor.1

theorem baseAnchor_unit : sqNorm baseAnchor=1 :=
  Upper.anchor_norm halfAngle_unit radius_sq_mul_denominator

theorem baseAnchor_y_pos : 0<baseAnchor.2 := by
  have hc := cosHalf_sq_gt
  change 0<radius*sinHalf*(4*cosHalf^2-1)
  exact mul_pos (mul_pos radius_pos sinHalf_pos) (by linarith)

theorem baseAnchor_x_mem : -1≤baseAnchor.1 ∧ baseAnchor.1≤1 := by
  have h := baseAnchor_unit
  dsimp [sqNorm] at h
  constructor <;> nlinarith [sq_nonneg baseAnchor.2,
    sq_nonneg (baseAnchor.1+1),sq_nonneg (baseAnchor.1-1)]

theorem beta_cos : Real.cos beta=baseAnchor.1 :=
  Real.cos_arccos baseAnchor_x_mem.1 baseAnchor_x_mem.2

theorem beta_sin : Real.sin beta=baseAnchor.2 := by
  have h := baseAnchor_unit
  have he : 1-baseAnchor.1^2=baseAnchor.2^2 := by dsimp [sqNorm] at h; linarith
  dsimp [beta]
  rw [Real.sin_arccos,he,Real.sqrt_sq_eq_abs,abs_of_pos baseAnchor_y_pos]

theorem anchorXBounds_contains : Contains anchorXBounds baseAnchor.1 := by
  have hc : Contains DiskCovering.N22.Lower.Candidate.Joint.Intervals.cosine cosHalf := cosine_bounds
  have h := mulBounds_contains radiusBounds_contains
    (mulBounds_contains hc
      (addBounds_contains (pointBounds_contains 1) DiskCovering.N22.Lower.Candidate.Joint.Intervals.fourX_contains))
  change Contains anchorXBounds _ at h
  convert h using 1
  dsimp [baseAnchor,Root.Construction.anchor,x]
  push_cast
  ring

/-- The angle belongs to this certified rational interval in units of pi. -/
theorem beta_bounds : Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo:ℝ)≤beta ∧ beta≤Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi:ℝ) := by
  have hlo := cosBounds_contains DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo ⟨anchor_checks.2.2.1,
    anchor_checks.2.2.2.1.trans anchor_checks.2.2.2.2.1⟩
  have hhi := cosBounds_contains DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi
    ⟨anchor_checks.2.2.1.trans anchor_checks.2.2.2.1,anchor_checks.2.2.2.2.1⟩
  have hax := anchorXBounds_contains
  have hleftBound : (anchorXBounds.hi:ℝ)≤((cosBounds DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo).lo:ℝ) := by
    exact_mod_cast anchor_checks.2.2.2.2.2.2.1
  have hrightBound : ((cosBounds DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi).hi:ℝ)≤(anchorXBounds.lo:ℝ) := by
    exact_mod_cast anchor_checks.2.2.2.2.2.1
  have hleft : baseAnchor.1≤Real.cos (Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo:ℝ)) :=
    hax.2.trans (hleftBound.trans hlo.1)
  have hright : Real.cos (Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi:ℝ))≤baseAnchor.1 :=
    hhi.2.trans (hrightBound.trans hax.1)
  have hb0 : 0≤beta := Real.arccos_nonneg _
  have hbpi : beta≤Real.pi := Real.arccos_le_pi _
  have hlpi : Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo:ℝ)≤Real.pi := by
    norm_num [DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo]
    nlinarith [Real.pi_pos]
  have hu0 : 0≤Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi:ℝ) := by
    apply mul_nonneg Real.pi_pos.le
    norm_num [DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi]
  constructor
  · by_contra! h
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hb0 hlpi h
    rw [beta_cos] at hc
    exact (not_lt_of_ge hleft) hc
  · by_contra! h
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hu0 hbpi h
    rw [beta_cos] at hc
    exact (not_lt_of_ge hright) hc

theorem beta_pos : 0<beta := by
  have h : 0<Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo:ℝ) := by
    apply mul_pos Real.pi_pos
    norm_num [DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo]
  exact h.trans_le beta_bounds.1

theorem beta_lt_halfAngle : beta<halfAngle := by
  have h : Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi:ℝ)<halfAngle := by
    dsimp [halfAngle]
    norm_num [DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi]
    nlinarith [Real.pi_pos]
  exact beta_bounds.2.trans_lt h

noncomputable def phase (e : Fin 14) : ℝ :=
  if e.val%2=0 then 2*(e.val/2:ℕ)*halfAngle+beta
  else 2*((e.val/2:ℕ)+1)*halfAngle-beta

theorem anchor_phase (e : Fin 14) : anchors e=(Real.cos (phase e),Real.sin (phase e)) := by
  have hx := beta_cos
  have hy := beta_sin
  dsimp [baseAnchor,Root.Construction.anchor] at hx hy
  unfold anchors phase
  split_ifs with he
  · apply Prod.ext <;>
      simp [orbit,angleRotation,Geometry.Basic.Rotation.apply,Root.Construction.anchor,
        Real.cos_add,Real.sin_add,hx,hy]
  · apply Prod.ext <;>
      simp [orbit,angleRotation,Geometry.Basic.Rotation.apply,Root.Construction.anchorBefore,
        Real.cos_sub,Real.sin_sub,hx,hy]; ring

theorem radius_lt_sin_cap : radius<Real.sin (Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap:ℝ)) := by
  have hs := sinBounds_contains DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap (by norm_num [DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap])
  have he : (radiusBounds.hi:ℝ)<(sinBounds DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap).lo := by
    exact_mod_cast anchor_checks.2.2.2.2.2.2.2
  exact radiusBounds_contains.2.trans_lt (he.trans_le hs.1)

theorem arcsin_le_cap {r : ℝ} (hr : 0≤r) (hrr : r≤radius) :
    Real.arcsin r≤Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap:ℝ) := by
  have hrdom : r∈Set.Icc (-1) 1 := ⟨by linarith, hrr.trans radius_lt_one.le⟩
  have hadom : Real.pi*(DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> norm_num [DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap] <;> nlinarith [Real.pi_pos]
  exact (Real.arcsin_le_iff_le_sin hrdom hadom).2 (hrr.trans radius_lt_sin_cap.le)

def steps (i j : Fin 14) : ℕ := min (Nat.dist i.val j.val) (14-Nat.dist i.val j.val)
def start (i j : Fin 14) : ℕ :=
  if Nat.dist i.val j.val≤7 then min i.val j.val else max i.val j.val
def referenceUpper (i j : Fin 14) : ℚ :=
  let d := steps i j
  if d%2=0 then (d:ℚ)/7
  else if start i j%2=0 then ((d+1:ℕ):ℚ)/7-2*DiskCovering.N22.Lower.Candidate.Joint.Gram.betaLo
  else ((d-1:ℕ):ℚ)/7+2*DiskCovering.N22.Lower.Candidate.Joint.Gram.betaHi
def targetUpper (i j : Fin 14) : ℚ := 2*(steps i j:ℚ)*DiskCovering.N22.Lower.Candidate.Joint.Gram.arcCap
def stepBounds (i j : Fin 14) : Bounds := mulBounds Exact.Interval.ScalarTrigInterval.piBounds
  (pointBounds (targetUpper i j-referenceUpper i j))
def divisorBounds (i j : Fin 14) : Bounds := mulBounds (stepBounds i j) (stepBounds i j)
def quotientBounds (i j : Fin 14) : Bounds := DiskCovering.N22.Lower.Candidate.Joint.Intervals.divide
  (mulBounds (pointBounds 2)
    (subBounds (subBounds (cosBounds (referenceUpper i j)) (cosBounds (targetUpper i j)))
      (mulBounds (sinBounds (referenceUpper i j)) (stepBounds i j))))
  (divisorBounds i j)

def coefficientCheck : Bool := decide (∀ i j : Fin 14,
  if steps i j=0 then DiskCovering.N22.Lower.Candidate.Joint.Gram.mu i j=0 ∧ referenceUpper i j=0 ∧ targetUpper i j=0
  else if steps i j=7 then DiskCovering.N22.Lower.Candidate.Joint.Gram.mu i j = -1
  else 0≤referenceUpper i j ∧ referenceUpper i j<targetUpper i j ∧
    targetUpper i j≤1 ∧ 0<(divisorBounds i j).lo ∧ DiskCovering.N22.Lower.Candidate.Joint.Gram.mu i j≤(quotientBounds i j).lo)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficientCheck_true : coefficientCheck=true := by native_decide

theorem quotient_contains (i j : Fin 14)
    (href : 0≤referenceUpper i j) (hlt : referenceUpper i j<targetUpper i j)
    (hu : targetUpper i j≤1) (hdiv : 0<(divisorBounds i j).lo) :
    Contains (quotientBounds i j)
      (coefficient (Real.pi*(referenceUpper i j:ℝ)) (Real.pi*(targetUpper i j:ℝ))) := by
  have hstep := mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains
    (pointBounds_contains (targetUpper i j-referenceUpper i j))
  have hstep' : Contains (stepBounds i j)
      (Real.pi*(targetUpper i j:ℝ)-Real.pi*(referenceUpper i j:ℝ)) := by
    change Contains (stepBounds i j) _ at hstep
    convert hstep using 1
    push_cast
    ring
  have hsquare := mulBounds_contains hstep' hstep'
  have hc := DiskCovering.N22.Lower.Candidate.Joint.Intervals.divide_contains hdiv
    (mulBounds_contains (pointBounds_contains 2)
      (subBounds_contains
        (subBounds_contains
          (cosBounds_contains _ ⟨href,hlt.le.trans hu⟩)
          (cosBounds_contains _ ⟨href.trans hlt.le,hu⟩))
        (mulBounds_contains (sinBounds_contains _ ⟨href,hlt.le.trans hu⟩) hstep')))
    hsquare
  have hltR : Real.pi*(referenceUpper i j:ℝ)<Real.pi*(targetUpper i j:ℝ) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hlt) Real.pi_pos
  rw [coefficient_eq_quotient hltR.ne']
  simpa only [quotientBounds,pow_two,Rat.cast_ofNat] using hc

/-- The integral coefficient is antitone also in its reference endpoint. -/
theorem coefficient_antitone_reference {a A t : ℝ}
    (ha0 : 0≤a) (haA : a≤A) (hApi : A≤Real.pi)
    (ht0 : 0≤t) (htpi : t≤Real.pi) : coefficient A t≤coefficient a t := by
  unfold coefficient
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hca : Continuous (kernel a t) := by fun_prop [kernel]
  have hcA : Continuous (kernel A t) := by fun_prop [kernel]
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (hcA.intervalIntegrable 0 1) (hca.intervalIntegrable 0 1)
  intro u hu
  have hx0 : 0≤a+u*(t-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) ha0,mul_nonneg hu.1 ht0]
  have hyPi : A+u*(t-A)≤Real.pi := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hApi),
      mul_nonneg hu.1 (sub_nonneg.mpr htpi)]
  have horder : a+u*(t-a)≤A+u*(t-A) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr haA)]
  exact mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi hx0 hyPi horder) (sub_nonneg.mpr hu.2)

/-- All-angle consumer for the twelve actual coefficient rows.  In particular
the endpoint t may lie on either side of the candidate reference a. -/
theorem coefficient_lower (i j : Fin 14) {a t : ℝ}
    (ha0 : 0≤a) (ha : a≤Real.pi*(referenceUpper i j:ℝ))
    (ht0 : 0≤t) (ht : t≤Real.pi*(targetUpper i j:ℝ)) :
    (DiskCovering.N22.Lower.Candidate.Joint.Gram.mu i j:ℝ)≤coefficient a t := by
  have checkResult := coefficientCheck_true
  unfold coefficientCheck at checkResult
  have hc := of_decide_eq_true checkResult
  change ∀ i j : Fin 14,_ at hc
  specialize hc i j
  by_cases hzero : steps i j=0
  · simp only [ite_eq_left hzero] at hc
    have ha' : a=0 := by rw [hc.2.1] at ha; norm_num at ha; linarith
    have ht' : t=0 := by rw [hc.2.2] at ht; norm_num at ht; linarith
    rw [hc.1,ha',ht',coefficient_self]
    norm_num
  · by_cases hseven : steps i j=7
    · simp only [ite_eq_right hzero,ite_eq_left hseven] at hc
      rw [hc]
      simpa only [Rat.cast_neg,Rat.cast_one] using coefficient_ge_neg_one a t
    · simp only [ite_eq_right hzero,ite_eq_right hseven] at hc
      obtain ⟨href,hlt,hu,hdiv,hmu⟩ := hc
      have hnum := (quotient_contains i j href hlt hu hdiv).1
      have hmuR : (DiskCovering.N22.Lower.Candidate.Joint.Gram.mu i j:ℝ)≤(quotientBounds i j).lo := by exact_mod_cast hmu
      have hApi : Real.pi*(referenceUpper i j:ℝ)≤Real.pi := by
        have hq : (referenceUpper i j:ℝ)≤1 := by exact_mod_cast hlt.le.trans hu
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq)]
      have hT0 : 0≤Real.pi*(targetUpper i j:ℝ) :=
        mul_nonneg Real.pi_pos.le (by exact_mod_cast href.trans hlt.le)
      have hTpi : Real.pi*(targetUpper i j:ℝ)≤Real.pi := by
        have hq : (targetUpper i j:ℝ)≤1 := by exact_mod_cast hu
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq)]
      exact (hmuR.trans hnum).trans
        ((coefficient_antitone_reference ha0 ha hApi hT0 hTpi).trans
          (coefficient_antitone ha0 (ha.trans hApi) ht0 ht hTpi))

end DiskCovering.N22.Lower.Candidate.Joint.Angles
