module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-!
Exact affine lower bounds on the principal chord phase asin(ℓ/2)/π for
the entire closed interval 0 ≤ ℓ ≤ 2.  The analytic proof uses convexity,
including continuity at the endpoint ℓ = 2.  An accepted rational row
checks a lower point value and the whole slope-error rectangle, not a
sample of lengths.  The separate finite perimeter gate checks the actual
quantity 2 k sin(2π/k), in the same normalized length units.
-/

namespace DiskCovering.Energy.Analytic.ChordPhaseCertificate

open Exact.Interval

noncomputable def value (ℓ : ℝ) : ℝ := Real.arcsin (ℓ/2)/Real.pi
noncomputable def phaseRoot (ℓ : ℝ) : ℝ := Real.sqrt (4-ℓ^2)
noncomputable def first (ℓ : ℝ) : ℝ := 1/(Real.pi*phaseRoot ℓ)
noncomputable def second (ℓ : ℝ) : ℝ := ℓ/(Real.pi*(phaseRoot ℓ)^3)

structure Certificate where
  anchor : ℚ
  lowerValue : ℚ
  slope : ℚ
  intercept : ℚ
  sinValue : Bounds
  root : Bounds
  deriving DecidableEq,Repr

def piBounds : Bounds :=
  ⟨314159265358979323846/10^20,314159265358979323847/10^20⟩

def rootRadicand (c : Certificate) : Bounds := pointBounds (4-c.anchor^2)

def denominator (c : Certificate) : Bounds := mulBounds piBounds c.root

def derivativeBox (c : Certificate) : Bounds := positiveInvBounds (denominator c)

def slopeError (c : Certificate) : Bounds :=
  mulBounds (subBounds (pointBounds c.slope) (derivativeBox c))
    ⟨-c.anchor,2-c.anchor⟩

def Facts (c : Certificate) : Prop :=
  0<c.anchor ∧ c.anchor<2 ∧ 0≤c.lowerValue ∧ c.lowerValue≤1/2 ∧
  CheckSqrt (rootRadicand c) c.root ∧ 0<c.root.lo ∧ 0<(denominator c).lo ∧
  c.sinValue.hi≤c.anchor/2 ∧
  c.slope*c.anchor-c.lowerValue+(slopeError c).hi≤c.intercept

instance (c : Certificate) : Decidable (Facts c) := by
  unfold Facts
  infer_instance

def check (c : Certificate) : Bool :=
  decide (Facts c) && SupportCapacity.TangentCertificate.checkSinPi c.lowerValue c.sinValue

theorem check_parts {c : Certificate} (h : check c=true) :
    Facts c ∧ SupportCapacity.TangentCertificate.checkSinPi c.lowerValue c.sinValue=true := by
  have hh := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hh.1,hh.2⟩

structure PerimeterCertificate where
  count : ℕ
  bound : ℚ
  sinValue : Bounds
  deriving DecidableEq,Repr

def perimeterFacts (c : PerimeterCertificate) : Prop :=
  4≤c.count ∧ 2*(c.count : ℚ)*c.sinValue.hi≤c.bound

instance (c : PerimeterCertificate) : Decidable (perimeterFacts c) := by
  unfold perimeterFacts
  infer_instance

def checkPerimeter (c : PerimeterCertificate) : Bool :=
  decide (perimeterFacts c) &&
    SupportCapacity.TangentCertificate.checkSinPi (2/(c.count : ℚ)) c.sinValue

noncomputable section

theorem phaseRoot_pos {ℓ : ℝ} (hℓ : ℓ∈Set.Ioo (0 : ℝ) 2) : 0<phaseRoot ℓ := by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_pos (sub_pos.mpr hℓ.2) (show 0<2+ℓ by linarith [hℓ.1])]

theorem hasDerivAt_value {ℓ : ℝ} (hℓ : ℓ∈Set.Ioo (0 : ℝ) 2) :
    HasDerivAt value (first ℓ) ℓ := by
  have hh := ((Real.hasDerivAt_arcsin (by linarith [hℓ.1] : ℓ/2≠-1)
    (by linarith [hℓ.2] : ℓ/2≠1)).comp ℓ ((hasDerivAt_id ℓ).div_const 2)).div_const Real.pi
  have hroot : Real.sqrt (1-(ℓ/2)^2)=phaseRoot ℓ/2 := by
    have h := DiskCovering.Energy.SupportCapacity.arcsin_root_normalize (j := 0) (c := ℓ) (T := 2)
      hℓ.1 (by simpa using hℓ.2)
    norm_num [DiskCovering.Energy.SupportCapacity.profileRoot] at h
    simpa [phaseRoot] using h
  have hpos := phaseRoot_pos hℓ
  convert hh using 1 <;> try rfl
  rw [hroot]
  unfold first
  field_simp [hpos.ne',Real.pi_ne_zero]

theorem hasDerivAt_first {ℓ : ℝ} (hℓ : ℓ∈Set.Ioo (0 : ℝ) 2) :
    HasDerivAt first (second ℓ) ℓ := by
  have hp := phaseRoot_pos hℓ
  have hrad : 4-ℓ^2≠0 := (Real.sqrt_pos.mp hp).ne'
  have hd : HasDerivAt phaseRoot (-ℓ/phaseRoot ℓ) ℓ := by
    have hh := ((hasDerivAt_const ℓ (4 : ℝ)).sub ((hasDerivAt_id ℓ).pow 2)).sqrt hrad
    convert hh using 1 <;> first | rfl | (dsimp [phaseRoot]; ring)
  have hh := (hasDerivAt_const ℓ (1 : ℝ)).div (hd.const_mul Real.pi) (by positivity)
  convert hh using 1 <;> try rfl
  unfold second
  field_simp [hp.ne',Real.pi_ne_zero]
  ring

theorem convexOn_value : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) value := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (by fun_prop [value])
    (fun ℓ hℓ => (hasDerivAt_value (by simpa only [interior_Icc] using hℓ)).hasDerivWithinAt)
    (fun ℓ hℓ => (hasDerivAt_first (by simpa only [interior_Icc] using hℓ)).hasDerivWithinAt)
  intro ℓ hℓ
  have hi : ℓ∈Set.Ioo (0 : ℝ) 2 := by simpa only [interior_Icc] using hℓ
  have hp := phaseRoot_pos hi
  unfold second
  exact div_nonneg hi.1.le (by positivity)

theorem tangent_lower {x ℓ : ℝ} (hx : x∈Set.Ioo (0 : ℝ) 2)
    (hℓ : ℓ∈Set.Icc (0 : ℝ) 2) :
    value x+first x*(ℓ-x)≤value ℓ := by
  have hx' : x∈Set.Icc (0 : ℝ) 2 := ⟨hx.1.le,hx.2.le⟩
  have hd := hasDerivAt_value hx
  by_cases hr : x<ℓ
  · have hs := convexOn_value.le_slope_of_hasDerivAt hx' hℓ hr hd
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr hr)).mp hs
    nlinarith
  · by_cases hl : ℓ<x
    · have hs := convexOn_value.slope_le_of_hasDerivAt hℓ hx' hl hd
      rw [slope_def_field] at hs
      have hm := (div_le_iff₀ (sub_pos.mpr hl)).mp hs
      nlinarith
    · have heq : ℓ=x := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp [heq]

theorem piBounds_contains : Contains piBounds Real.pi := by
  constructor <;> norm_num [piBounds] <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem root_contains {c : Certificate} (h : check c=true) :
    Contains c.root (phaseRoot c.anchor) := by
  obtain ⟨hf,hsin⟩ := check_parts h
  obtain ⟨hx0,hx2,hy0,hy2,hroot,hlo,hden,hpoint,hline⟩ := hf
  have ha : Contains (rootRadicand c) (4-(c.anchor : ℝ)^2) := by
    have hh := pointBounds_contains (4-c.anchor^2)
    push_cast at hh
    exact hh
  exact Exact.Interval.sqrt hroot ha

theorem derivative_contains {c : Certificate} (h : check c=true) :
    Contains (derivativeBox c) (first c.anchor) := by
  obtain ⟨hf,hsin⟩ := check_parts h
  obtain ⟨hx0,hx2,hy0,hy2,hroot,hlo,hden,hpoint,hline⟩ := hf
  have hd := mulBounds_contains piBounds_contains (root_contains h)
  simpa [derivativeBox,first,one_div] using positiveInvBounds_contains hden hd

theorem point_lower {c : Certificate} (h : check c=true) :
    (c.lowerValue : ℝ)≤value c.anchor := by
  obtain ⟨hf,hsin⟩ := check_parts h
  obtain ⟨hx0,hx2,hy0,hy2,hroot,hlo,hden,hpoint,hline⟩ := hf
  have hs := SupportCapacity.TangentCertificate.checkSinPi_sound hsin
  have hpointR : (c.sinValue.hi : ℝ)≤(c.anchor : ℝ)/2 := by exact_mod_cast hpoint
  have hy0R : (0 : ℝ)≤c.lowerValue := by exact_mod_cast hy0
  have hy2R : (c.lowerValue : ℝ)≤1/2 := by
    have hh : (c.lowerValue : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hy2
    simpa using hh
  have ha := Real.arcsin_le_arcsin (hs.2.trans hpointR)
  rw [Real.arcsin_sin
    (by nlinarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi*(c.lowerValue : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(c.lowerValue : ℝ)≤Real.pi/2)] at ha
  exact (le_div_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using ha)

/-- The accepted rational affine row on every physical chord length. -/
theorem sound {c : Certificate} (h : check c=true) {ℓ : ℝ}
    (hℓ : ℓ∈Set.Icc (0 : ℝ) 2) :
    (c.slope : ℝ)*ℓ-value ℓ≤(c.intercept : ℝ) := by
  obtain ⟨hf,hsin⟩ := check_parts h
  obtain ⟨hx0,hx2,hy0,hy2,hroot,hlo,hden,hpoint,hline⟩ := hf
  have hx : (c.anchor : ℝ)∈Set.Ioo (0 : ℝ) 2 :=
    ⟨by exact_mod_cast hx0,by exact_mod_cast hx2⟩
  have ht := tangent_lower hx hℓ
  have hp := point_lower h
  have hd := subBounds_contains (pointBounds_contains c.slope) (derivative_contains h)
  have hrect : Contains ⟨-c.anchor,2-c.anchor⟩ (ℓ-(c.anchor : ℝ)) := by
    constructor <;> push_cast <;> linarith [hℓ.1,hℓ.2]
  have herr := (mulBounds_contains hd hrect).2
  have hlineR : (c.slope : ℝ)*(c.anchor : ℝ)-(c.lowerValue : ℝ)+
      ((slopeError c).hi : ℝ)≤(c.intercept : ℝ) := by exact_mod_cast hline
  change ((c.slope : ℝ)-first c.anchor)*(ℓ-(c.anchor : ℝ))≤
    ((slopeError c).hi : ℝ) at herr
  nlinarith

/-- A finite sine certificate bounds the whole closed-star perimeter
quantity; it has no hypothesis about a numerical sample. -/
theorem perimeter_sound {c : PerimeterCertificate} (h : checkPerimeter c=true) :
    2*(c.count : ℝ)*Real.sin (2*Real.pi/(c.count : ℝ))≤(c.bound : ℝ) := by
  have hh := Bool.and_eq_true_iff.mp h
  have hf : perimeterFacts c := of_decide_eq_true hh.1
  have hs := SupportCapacity.TangentCertificate.checkSinPi_sound hh.2
  have hid : Real.pi*((2/(c.count : ℚ) : ℚ) : ℝ)=2*Real.pi/(c.count : ℝ) := by
    push_cast
    ring
  rw [hid] at hs
  have hm := mul_le_mul_of_nonneg_left hs.2 (show 0≤2*(c.count : ℝ) by positivity)
  have hb : 2*(c.count : ℝ)*(c.sinValue.hi : ℝ)≤(c.bound : ℝ) := by
    exact_mod_cast hf.2
  exact hm.trans hb


end
end DiskCovering.Energy.Analytic.ChordPhaseCertificate
