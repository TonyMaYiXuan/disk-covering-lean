module

public import DiskCovering.N21.Lower.Classification.ScalarPointCertificate

@[expose] public section

/-! Pure rational values of the original closed E-envelope formula.
These certificates contain no maximizer or concavity assumptions. They
bound the displayed real expression at their own exact rational reference.
-/

namespace DiskCovering.N21.Lower.Classification.B13EnvelopePoint

open Exact.Interval
open DiskCovering.N21.Lower.Classification.Capacity Capacity.ScalarPointCertificate
open Energy.SupportCapacity.ScalarPointCertificate (reciprocal reciprocal_contains)

def eta : ℚ := 1/8
noncomputable def R (a : ℝ) : ℝ := ownerDistance a-1
noncomputable def phase (a : ℝ) : ℝ :=
  ((eta : ℝ)*(R a^2+1)+1)/(R a*(1+2*(eta : ℝ)))
noncomputable def discriminant (a : ℝ) : ℝ := R a^2-2*R a*phase a+1
noncomputable def cosine (a : ℝ) : ℝ := (R a-phase a)/Real.sqrt (discriminant a)
noncomputable def closedValue (a : ℝ) : ℝ :=
  Real.arccos (cosine a)/Real.pi-(eta : ℝ)*Real.arccos (phase a)/Real.pi

structure Certificate where
  reference : ℚ
  sinRef : Bounds
  cosRef : Bounds
  rootRadial : Bounds
  rootDistance : Bounds
  eUpper : ℚ
  uLower : ℚ
  cosUpperE : Bounds
  cosLowerU : Bounds

def radialRadicand (c : Certificate) : Bounds :=
  subBounds (pointBounds (rationalU^2)) (mulBounds c.sinRef c.sinRef)
def radialBounds (c : Certificate) : Bounds :=
  scaleBounds (subBounds c.cosRef c.rootRadial) rationalU⁻¹
def rBounds (c : Certificate) : Bounds :=
  subBounds (radialBounds c) (pointBounds 1)
def phaseNumerator (c : Certificate) : Bounds :=
  addBounds (scaleBounds
    (addBounds (mulBounds (rBounds c) (rBounds c)) (pointBounds 1)) eta) (pointBounds 1)
def phaseDenominator (c : Certificate) : Bounds :=
  scaleBounds (rBounds c) (1+2*eta)
def phaseBounds (c : Certificate) : Bounds :=
  mulBounds (phaseNumerator c) (reciprocal (phaseDenominator c))
def discriminantBounds (c : Certificate) : Bounds :=
  addBounds (subBounds (mulBounds (rBounds c) (rBounds c))
    (scaleBounds (mulBounds (rBounds c) (phaseBounds c)) 2)) (pointBounds 1)
def cosineBounds (c : Certificate) : Bounds :=
  mulBounds (subBounds (rBounds c) (phaseBounds c)) (reciprocal c.rootDistance)
def upper (c : Certificate) : ℚ := c.eUpper-eta*c.uLower

def check (c : Certificate) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn (c.reference/2) c.sinRef.lo c.sinRef.hi &&
  Exact.Interval.RationalTrig.checkCosTurn (c.reference/2) c.cosRef.lo c.cosRef.hi &&
  Exact.Interval.RationalTrig.checkCosTurn (c.eUpper/2) c.cosUpperE.lo c.cosUpperE.hi &&
  Exact.Interval.RationalTrig.checkCosTurn (c.uLower/2) c.cosLowerU.lo c.cosLowerU.hi &&
  decide (0 ≤ c.reference ∧ c.reference < 1/2 ∧ c.sinRef.hi < rationalU ∧
    CheckSqrt (radialRadicand c) c.rootRadial ∧
    1 < (rBounds c).lo ∧ 0 < (phaseDenominator c).lo ∧
    0 < (phaseBounds c).lo ∧ (phaseBounds c).hi < 1 ∧
    CheckSqrt (discriminantBounds c) c.rootDistance ∧
    0 < c.rootDistance.lo ∧
    0 ≤ (cosineBounds c).lo ∧ (cosineBounds c).hi ≤ 1 ∧
    0 ≤ c.eUpper ∧ c.eUpper ≤ 1/2 ∧
    0 ≤ c.uLower ∧ c.uLower ≤ 1/2 ∧
    c.cosUpperE.hi ≤ (cosineBounds c).lo ∧
    (phaseBounds c).hi ≤ c.cosLowerU.lo)

structure Facts (c : Certificate) : Prop where
  radial : Contains (radialBounds c) (ownerDistance (c.reference : ℝ))
  shifted : Contains (rBounds c) (R (c.reference : ℝ))
  phase : Contains (phaseBounds c) (B13EnvelopePoint.phase (c.reference : ℝ))
  root : Contains c.rootDistance (Real.sqrt (discriminant (c.reference : ℝ)))
  cosine : Contains (cosineBounds c) (B13EnvelopePoint.cosine (c.reference : ℝ))
  value_le : closedValue (c.reference : ℝ) ≤ (upper c : ℝ)

theorem sound (c : Certificate) (hc : check c = true) : Facts c := by
  have h := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  rcases h with ⟨hs,hco,he,hu,href0,href1,hsU,hroot,hR,hden,hphase0,hphase1,
    hdist,hdist0,hcos0,hcos1,he0,he1,hu0,hu1,hE,hU⟩
  have hsin := sin_pi_contains c.reference c.sinRef hs
  have hcos := cos_pi_contains c.reference c.cosRef hco
  have hrad : Contains (radialRadicand c)
      (U^2-Real.sin (Real.pi*(c.reference : ℝ))^2) := by
    have hU : Contains (pointBounds (rationalU^2)) (U^2) := by
      have hcast : ((rationalU^2 : ℚ) : ℝ) = U^2 := by
        norm_num [rationalU, U]
      rw [← hcast]
      exact pointBounds_contains (rationalU^2)
    simpa only [radialRadicand,pow_two] using
      subBounds_contains hU (mulBounds_contains hsin hsin)
  have hrootR := Exact.Interval.sqrt hroot hrad
  have ht : Contains (radialBounds c) (ownerDistance (c.reference : ℝ)) := by
    have h := scaleBounds_contains (subBounds_contains hcos hrootR) rationalU⁻¹
    simpa [radialBounds,ownerDistance,rationalU,U,div_eq_mul_inv] using h
  have hone : Contains (pointBounds 1) (1 : ℝ) := by
    simpa only [Rat.cast_one] using pointBounds_contains 1
  have hr : Contains (rBounds c) (R (c.reference : ℝ)) :=
    subBounds_contains ht hone
  have hnum : Contains (phaseNumerator c)
      ((eta : ℝ)*(R (c.reference : ℝ)^2+1)+1) := by
    have h := addBounds_contains
      (scaleBounds_contains (addBounds_contains (mulBounds_contains hr hr)
        (pointBounds_contains 1)) eta) (pointBounds_contains 1)
    simpa [phaseNumerator,pow_two,mul_comm] using h
  have hdenR : Contains (phaseDenominator c)
      (R (c.reference : ℝ)*(1+2*(eta : ℝ))) := by
    have h := scaleBounds_contains hr (1+2*eta)
    simpa [phaseDenominator] using h
  have hphase : Contains (phaseBounds c) (phase (c.reference : ℝ)) := by
    have h := mulBounds_contains hnum (reciprocal_contains hden hdenR)
    simpa [phaseBounds,phase,div_eq_mul_inv] using h
  have hdisc : Contains (discriminantBounds c) (discriminant (c.reference : ℝ)) := by
    have h := addBounds_contains
      (subBounds_contains (mulBounds_contains hr hr)
        (scaleBounds_contains (mulBounds_contains hr hphase) 2)) (pointBounds_contains 1)
    simpa [discriminantBounds,discriminant,pow_two,mul_assoc,mul_comm,mul_left_comm] using h
  have hd := Exact.Interval.sqrt hdist hdisc
  have hratio : Contains (cosineBounds c) (cosine (c.reference : ℝ)) := by
    have h := mulBounds_contains (subBounds_contains hr hphase)
      (reciprocal_contains hdist0 hd)
    simpa [cosineBounds,cosine,div_eq_mul_inv] using h
  have hecos := cos_pi_contains c.eUpper c.cosUpperE he
  have hucos := cos_pi_contains c.uLower c.cosLowerU hu
  have he0R : (0 : ℝ) ≤ c.eUpper := by exact_mod_cast he0
  have he1R : (c.eUpper : ℝ) ≤ 1/2 := by
    have h : (c.eUpper : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast he1
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hu0R : (0 : ℝ) ≤ c.uLower := by exact_mod_cast hu0
  have hu1R : (c.uLower : ℝ) ≤ 1/2 := by
    have h : (c.uLower : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hu1
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hER : (c.cosUpperE.hi : ℝ) ≤ (cosineBounds c).lo := by exact_mod_cast hE
  have hUR : ((phaseBounds c).hi : ℝ) ≤ c.cosLowerU.lo := by exact_mod_cast hU
  have heorder : Real.cos (Real.pi*(c.eUpper : ℝ)) ≤ cosine (c.reference : ℝ) :=
    hecos.2.trans (hER.trans hratio.1)
  have huorder : phase (c.reference : ℝ) ≤ Real.cos (Real.pi*(c.uLower : ℝ)) :=
    hphase.2.trans (hUR.trans hucos.1)
  have heangle := Real.arccos_le_arccos heorder
  have huangle := Real.arccos_le_arccos huorder
  rw [Real.arccos_cos (by positivity : 0 ≤ Real.pi*(c.eUpper : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(c.eUpper : ℝ) ≤ Real.pi)] at heangle
  rw [Real.arccos_cos (by positivity : 0 ≤ Real.pi*(c.uLower : ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(c.uLower : ℝ) ≤ Real.pi)] at huangle
  have hevalue : Real.arccos (cosine (c.reference : ℝ))/Real.pi ≤
      (c.eUpper : ℝ) := (div_le_iff₀ Real.pi_pos).2 (by nlinarith)
  have huvalue : (c.uLower : ℝ) ≤
      Real.arccos (phase (c.reference : ℝ))/Real.pi :=
    (le_div_iff₀ Real.pi_pos).2 (by nlinarith)
  have heta : (0 : ℝ) ≤ eta := by norm_num [eta]
  have hmul := mul_le_mul_of_nonneg_left huvalue heta
  have hv : closedValue (c.reference : ℝ) ≤ (upper c : ℝ) := by
    dsimp [closedValue,upper]
    push_cast
    rw [mul_div_assoc]
    linarith
  exact ⟨ht,hr,hphase,hd,hratio,hv⟩

theorem point_physical (c : Certificate) (hc : check c = true) :
    (c.reference : ℝ) ∈ Set.Icc 0 (Real.arcsin U/Real.pi) := by
  have h := hc
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  rcases h with ⟨hs,_,_,_,href0,href1,hsU,_⟩
  by_cases hz : c.reference=0
  · rw [hz,Rat.cast_zero]
    refine ⟨le_rfl,?_⟩
    apply div_nonneg ?_ Real.pi_pos.le
    have h := Real.arcsin_le_arcsin (show (0 : ℝ) ≤ U by norm_num [U])
    simpa using h
  · exact interior_subset
      (reference_interior (lt_of_le_of_ne href0 (Ne.symm hz)) href1 hsU
        (sin_pi_contains c.reference c.sinRef hs).2)

end DiskCovering.N21.Lower.Classification.B13EnvelopePoint

