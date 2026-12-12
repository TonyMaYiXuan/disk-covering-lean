module

public import DiskCovering.Energy.SupportCapacity.SupportCapacity
public import DiskCovering.Exact.Interval.IntervalPositiveInverse
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
Exact certificates for global affine bounds on the five basic capacities.
Only rational endpoints are stored.  The checker proves the point value and
the entire slope-error rectangle; concavity then extends the bound to every
physical arc, including the right endpoint.  It does not sample that arc.
-/

namespace DiskCovering.Energy.SupportCapacity.TangentCertificate

open Exact.Interval

structure Certificate where
  kind : BasicKind
  anchor : ℚ
  value : ℚ
  intercept : ℚ
  price : ℚ
  sinAnchor : Bounds
  cosAnchor : Bounds
  sinValue : Bounds
  root : Bounds
  radialProfileRoot : Bounds
  deriving DecidableEq,Repr

def checkSinPi (a : ℚ) (b : Bounds) : Bool :=
  if a=0 then decide (b.lo ≤ 0 ∧ 0 ≤ b.hi)
  else Exact.Interval.RationalTrig.checkSinTurn (a/2) b.lo b.hi

def checkCosPi (a : ℚ) (b : Bounds) : Bool :=
  if a=0 then decide (b.lo ≤ 1 ∧ 1 ≤ b.hi)
  else Exact.Interval.RationalTrig.checkCosTurn (a/2) b.lo b.hi

def radicand (r : ℚ) (d : Certificate) : Bounds :=
  subBounds (pointBounds (r^2)) (nonnegativePowBounds d.sinAnchor 2)

def radial (r : ℚ) (d : Certificate) : Bounds :=
  scaleBounds (subBounds d.cosAnchor d.root) r⁻¹

def shifted (r : ℚ) (d : Certificate) : Bounds :=
  subBounds (radial r d) (pointBounds d.kind.shift)

def profileRadicand (r : ℚ) (d : Certificate) : Bounds :=
  subBounds (nonnegativePowBounds (shifted r d) 2)
    (pointBounds ((d.kind.span : ℚ)^2))

def denominator (r : ℚ) (d : Certificate) : Bounds :=
  mulBounds (mulBounds d.root (shifted r d)) d.radialProfileRoot

/-- Bounds on the negative derivative, with the pi factors cancelled. -/
def negativeSlope (r : ℚ) (d : Certificate) : Bounds :=
  mulBounds
    (mulBounds (scaleBounds d.sinAnchor d.kind.span) (radial r d))
    (positiveInvBounds (denominator r d))

def slopeError (r A : ℚ) (d : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds d.price) (negativeSlope r d))
    ⟨-d.anchor,A-d.anchor⟩

def Facts (r A : ℚ) (d : Certificate) : Prop :=
  0 < r ∧ 0 ≤ d.anchor ∧ d.anchor ≤ 1/2 ∧
  0 ≤ d.value ∧ d.value ≤ 1/2 ∧
  0 ≤ d.sinAnchor.lo ∧ d.sinAnchor.hi < r ∧
  CheckSqrt (radicand r d) d.root ∧
  (d.kind.span : ℚ) < (shifted r d).lo ∧
  CheckSqrt (profileRadicand r d) d.radialProfileRoot ∧
  0 < (denominator r d).lo ∧
  (d.kind.span : ℚ)/(shifted r d).lo ≤ d.sinValue.lo ∧
  d.value+d.price*d.anchor+(slopeError r A d).hi ≤ d.intercept ∧
  0 ≤ d.price ∧ 0 ≤ d.intercept-d.price*A

instance (r A : ℚ) (d : Certificate) : Decidable (Facts r A d) := by
  unfold Facts
  infer_instance

def check (r A : ℚ) (d : Certificate) : Bool :=
  ((decide (Facts r A d) && checkSinPi d.anchor d.sinAnchor) &&
    checkCosPi d.anchor d.cosAnchor) && checkSinPi d.value d.sinValue

theorem check_facts {r A : ℚ} {d : Certificate} (h : check r A d=true) : Facts r A d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1

noncomputable section

theorem checkSinPi_sound {a : ℚ} {b : Bounds} (h : checkSinPi a b=true) :
    Contains b (Real.sin (Real.pi*(a : ℝ))) := by
  by_cases ha : a=0
  · subst a
    have hb : b.lo ≤ 0 ∧ 0 ≤ b.hi := by
      exact of_decide_eq_true (by simpa [checkSinPi] using h)
    simp only [Rat.cast_zero,mul_zero,Real.sin_zero]
    exact ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
  · have hb := Exact.Interval.RationalTrig.sinTurnBounds_sound (a/2) b.lo b.hi
      (by simpa [checkSinPi,ha] using h)
    have he : 2*Real.pi*((a/2 : ℚ) : ℝ)=Real.pi*(a : ℝ) := by push_cast; ring
    change (b.lo : ℝ) ≤ Real.sin (Real.pi*(a : ℝ)) ∧
      Real.sin (Real.pi*(a : ℝ)) ≤ (b.hi : ℝ)
    simpa only [he] using hb

theorem checkCosPi_sound {a : ℚ} {b : Bounds} (h : checkCosPi a b=true) :
    Contains b (Real.cos (Real.pi*(a : ℝ))) := by
  by_cases ha : a=0
  · subst a
    have hb : b.lo ≤ 1 ∧ 1 ≤ b.hi := by
      exact of_decide_eq_true (by simpa [checkCosPi] using h)
    simp only [Rat.cast_zero,mul_zero,Real.cos_zero]
    exact ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
  · have hb := Exact.Interval.RationalTrig.cosTurnBounds_sound (a/2) b.lo b.hi
      (by simpa [checkCosPi,ha] using h)
    have he : 2*Real.pi*((a/2 : ℚ) : ℝ)=Real.pi*(a : ℝ) := by push_cast; ring
    change (b.lo : ℝ) ≤ Real.cos (Real.pi*(a : ℝ)) ∧
      Real.cos (Real.pi*(a : ℝ)) ≤ (b.hi : ℝ)
    simpa only [he] using hb

theorem anchor_mem {r A : ℚ} {d : Certificate}
    (h : check r A d=true) (hbound : 17*(r : ℝ)^2 ≤ 1) :
    (d.anchor : ℝ) ∈ Set.Ico 0 (maxArc r) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hrest⟩ := check_facts h
  have hrR : (0 : ℝ)<r := by exact_mod_cast hr
  have haR : (0 : ℝ)≤d.anchor := by exact_mod_cast ha0
  have haR1 : (d.anchor : ℝ)≤1/2 := by
    have hc : (d.anchor : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast ha1
    norm_num at hc ⊢
    exact hc
  have hs := checkSinPi_sound (show checkSinPi d.anchor d.sinAnchor=true by
    unfold check at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2)
  have hsin : Real.sin (Real.pi*(d.anchor : ℝ)) < (r : ℝ) :=
    hs.2.trans_lt (by exact_mod_cast hshi)
  refine ⟨haR,?_⟩
  by_contra hn
  have hle : Real.arcsin (r : ℝ) ≤ Real.pi*(d.anchor : ℝ) := by
    have hmax : maxArc (r : ℝ) ≤ d.anchor := le_of_not_gt hn
    have hh := mul_le_mul_of_nonneg_left hmax Real.pi_pos.le
    simpa [maxArc,div_eq_mul_inv,Real.pi_ne_zero,mul_assoc,mul_comm,mul_left_comm] using hh
  have hsinle := Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin (r : ℝ))
    (show Real.pi*(d.anchor : ℝ) ≤ Real.pi/2 by nlinarith [Real.pi_pos]) hle
  rw [Real.sin_arcsin (by linarith : -1 ≤ (r : ℝ))
    (radius_lt_one hrR hbound).le] at hsinle
  linarith

theorem radial_contains {r A : ℚ} {d : Certificate}
    (h : check r A d=true) : Contains (radial r d) (radialT r d.anchor) ∧
      Contains d.root (radialRoot r d.anchor) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hrest⟩ := check_facts h
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hs := checkSinPi_sound hc.1.1.2
  have hcos := checkCosPi_sound hc.1.2
  have hp := nonnegativePowBounds_contains hs0 hs 2
  have harg := subBounds_contains (pointBounds_contains (r^2)) hp
  have hv : Contains d.root (radialRoot r d.anchor) := by
    apply Exact.Interval.sqrt hroot
    simpa [radicand,radialRoot] using harg
  constructor
  · have ht := scaleBounds_contains (subBounds_contains hcos hv) r⁻¹
    simpa [radial,radialT,outerRadius,div_eq_mul_inv] using ht
  · exact hv

theorem shifted_contains {r A : ℚ} {d : Certificate} (h : check r A d=true) :
    Contains (shifted r d) (radialT r d.anchor-(d.kind.shift : ℝ)) := by
  simpa [shifted] using subBounds_contains (radial_contains h).1
    (pointBounds_contains (d.kind.shift : ℚ))

theorem profile_contains {r A : ℚ} {d : Certificate} (h : check r A d=true) :
    Contains d.radialProfileRoot
      (profileRoot d.kind.shift d.kind.span (radialT r d.anchor)) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hrest⟩ := check_facts h
  have hc : (0 : ℚ)<d.kind.span := by cases d.kind <;> norm_num [DiskCovering.Energy.SupportCapacity.BasicKind.span]
  have hX0 : 0 ≤ (shifted r d).lo := (hc.trans hX).le
  apply Exact.Interval.sqrt hW
  have harg := subBounds_contains
    (nonnegativePowBounds_contains hX0 (shifted_contains h) 2)
    (pointBounds_contains ((d.kind.span : ℚ)^2))
  have hpow : (((d.kind.span : ℚ)^2 : ℚ) : ℝ) = (d.kind.span : ℝ)^2 := by
    push_cast
    rfl
  rw [hpow] at harg
  simpa [profileRadicand,profileRoot] using harg

theorem negativeSlope_contains {r A : ℚ} {d : Certificate}
    (h : check r A d=true) (hbound : 17*(r : ℝ)^2 ≤ 1) :
    Contains (negativeSlope r d) (-basicFirst d.kind r d.anchor) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hden,hrest⟩ := check_facts h
  have hrR : (0 : ℝ)<r := by exact_mod_cast hr
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hs := checkSinPi_sound hc.1.1.2
  obtain ⟨ht,hv⟩ := radial_contains h
  have hx := shifted_contains h
  have hw := profile_contains h
  have hd := mulBounds_contains (mulBounds_contains hv hx) hw
  have hn := mulBounds_contains (scaleBounds_contains hs (d.kind.span : ℚ)) ht
  have hh := mulBounds_contains hn (positiveInvBounds_contains hden hd)
  have ha := anchor_mem h hbound
  obtain ⟨hcR,hXR⟩ := basic_profile_domain d.kind hrR hbound ⟨ha.1,ha.2.le⟩
  have hvp : 0 < radialRoot (r : ℝ) d.anchor :=
    Real.sqrt_pos.mpr (radicand_pos hrR hbound ha.1 ha.2)
  have hwp := profileRoot_pos hcR hXR
  simp only [Rat.cast_natCast] at hh
  change Contains (negativeSlope r d)
    ((Real.sin (Real.pi*(d.anchor : ℝ)) * (d.kind.span : ℝ) *
      radialT r d.anchor) *
      (radialRoot r d.anchor *
        (radialT r d.anchor-(d.kind.shift : ℝ)) *
        profileRoot d.kind.shift d.kind.span (radialT r d.anchor))⁻¹) at hh
  have heq : (Real.sin (Real.pi*(d.anchor : ℝ)) * (d.kind.span : ℝ) *
      radialT r d.anchor) *
      (radialRoot r d.anchor *
        (radialT r d.anchor-(d.kind.shift : ℝ)) *
        profileRoot d.kind.shift d.kind.span (radialT r d.anchor))⁻¹ =
      -basicFirst d.kind r d.anchor := by
    unfold basicFirst profileFirst radialFirst
    field_simp [Real.pi_ne_zero,hvp.ne',hwp.ne',(hcR.trans hXR).ne']
  simpa only [heq] using hh

theorem value_upper {r A : ℚ} {d : Certificate}
    (h : check r A d=true) (_hbound : 17*(r : ℝ)^2 ≤ 1) :
    basicCapacity d.kind r d.anchor ≤ (d.value : ℝ) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hden,hvalue,hrest⟩ := check_facts h
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hsy := checkSinPi_sound hc.2
  have hx := shifted_contains h
  have hspan : (0 : ℝ)<d.kind.span := (d.kind.parameters).1
  have hXr : (d.kind.span : ℝ)<((shifted r d).lo : ℝ) := by exact_mod_cast hX
  have hvalueR : (d.kind.span : ℝ)/((shifted r d).lo : ℝ) ≤ (d.sinValue.lo : ℝ) := by
    exact_mod_cast hvalue
  have hratio : (d.kind.span : ℝ)/(radialT r d.anchor-(d.kind.shift : ℝ)) ≤
      Real.sin (Real.pi*(d.value : ℝ)) :=
    (div_le_div_of_nonneg_left hspan.le (hspan.trans hXr) hx.1).trans
      (hvalueR.trans hsy.1)
  have harc := Real.arcsin_le_arcsin hratio
  have hyR0 : (0 : ℝ)≤d.value := by exact_mod_cast hy0
  have hyR1 : (d.value : ℝ)≤1/2 := by
    have hc : (d.value : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hy1
    norm_num at hc ⊢
    exact hc
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] :
    -(Real.pi/2) ≤ Real.pi*(d.value : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(d.value : ℝ) ≤ Real.pi/2)] at harc
  unfold basicCapacity profile
  exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith)

/-- The checked affine function bounds the actual capacity everywhere.
The slope need not be rounded in a particular direction: the exact checked
rectangle pays for both derivative error and its multiplication by x−a₀. -/
theorem sound {r A : ℚ} {d : Certificate}
    (h : check r A d=true) (hbound : 17*(r : ℝ)^2 ≤ 1)
    (hArc : maxArc (r : ℝ) ≤ (A : ℝ)) {a : ℝ}
    (ha : a ∈ physicalDomain r) :
    basicCapacity d.kind r a ≤ (d.intercept : ℝ)-(d.price : ℝ)*a := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hden,hvalue,hP,hQ,hline⟩ := check_facts h
  have hrR : (0 : ℝ)<r := by exact_mod_cast hr
  have htan := basicCapacity_le_tangent_of_sq d.kind hrR hbound
    (anchor_mem h hbound) ha
  have hv := value_upper h hbound
  have hd := negativeSlope_contains h hbound
  have he := subBounds_contains (pointBounds_contains d.price) hd
  have hrect : Contains ⟨-d.anchor,A-d.anchor⟩ (a-(d.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith [ha.1]
    · push_cast
      linarith [ha.2,hArc]
  have hm := (mulBounds_contains he hrect).2
  have hPr : (d.value : ℝ)+(d.price : ℝ)*(d.anchor : ℝ)+
      ((slopeError r A d).hi : ℝ) ≤ (d.intercept : ℝ) := by exact_mod_cast hP
  change ((d.price : ℝ)- -basicFirst d.kind r d.anchor)*(a-(d.anchor : ℝ)) ≤
    ((slopeError r A d).hi : ℝ) at hm
  nlinarith

theorem line_nonnegative {r A : ℚ} {d : Certificate}
    (h : check r A d=true) {a : ℝ} (ha : a ≤ (A : ℝ)) :
    0 ≤ (d.intercept : ℝ)-(d.price : ℝ)*a := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hden,hvalue,hP,hQ,hline⟩ := check_facts h
  have hQR : (0 : ℝ)≤d.price := by exact_mod_cast hQ
  have hLR : (0 : ℝ)≤(d.intercept : ℝ)-(d.price : ℝ)*(A : ℝ) := by exact_mod_cast hline
  nlinarith [mul_le_mul_of_nonneg_left ha hQR]


end
end DiskCovering.Energy.SupportCapacity.TangentCertificate
