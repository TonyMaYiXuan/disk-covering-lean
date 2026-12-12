module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangent
public import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-!
# Rational reference-point certificates for the actual F/G support lines

All trigonometric inputs are checked at the specified rational turn.  Square
roots are checked by squaring rational endpoints.  The derivative enclosure
is evaluated from the same sine, radial distance, and square roots as the
function value; there is no independent scalar-derivative oracle.
-/

namespace DiskCovering.Energy.SupportCapacity.ScalarPointCertificate

open Exact.Interval
open DiskCovering.Energy.SupportCapacity.RadialCalculus DiskCovering.Energy.SupportCapacity.CapacityCalculus

def reciprocal (a : Bounds) : Bounds := ⟨a.hi⁻¹, a.lo⁻¹⟩

theorem reciprocal_contains {a : Bounds} {x : ℝ} (ha : 0 < a.lo)
    (hx : Contains a x) : Contains (reciprocal a) x⁻¹ :=
  Exact.Interval.inv ⟨Or.inl ha, le_rfl, le_rfl⟩ hx

structure Certificate where
  repeated : Bool
  reference : ℚ
  price : ℚ
  intercept : ℚ
  cosRef : Bounds
  sinRef : Bounds
  rootRadial : Bounds
  rootOuter : Bounds
  valueHi : ℚ
  sinValue : Bounds

def numerator (c : Certificate) : ℚ := if c.repeated then 2 else 1
def offset (c : Certificate) : ℚ := if c.repeated then 0 else 1
def radialRadicand (r : ℚ) (c : Certificate) : Bounds :=
  subBounds (pointBounds (r ^ 2)) (mulBounds c.sinRef c.sinRef)
def distance (r : ℚ) (c : Certificate) : Bounds :=
  scaleBounds (subBounds c.cosRef c.rootRadial) r⁻¹
def outerDistance (r : ℚ) (c : Certificate) : Bounds :=
  subBounds (distance r c) (pointBounds (offset c))
def outerRadicand (r : ℚ) (c : Certificate) : Bounds :=
  subBounds (mulBounds (outerDistance r c) (outerDistance r c))
    (pointBounds (numerator c ^ 2))
def argument (r : ℚ) (c : Certificate) : Bounds :=
  scaleBounds (reciprocal (outerDistance r c)) (numerator c)
def denominator (r : ℚ) (c : Certificate) : Bounds :=
  mulBounds (mulBounds (outerDistance r c) c.rootOuter) c.rootRadial
def derivativeBounds (r : ℚ) (c : Certificate) : Bounds :=
  negBounds (mulBounds
    (scaleBounds (mulBounds c.sinRef (distance r c)) (numerator c))
    (reciprocal (denominator r c)))
def tangent (r cap : ℚ) (c : Certificate) : DiskCovering.Energy.SupportCapacity.TangentSupport.Certificate :=
  { reference := c.reference
    price := c.price
    valueHi := c.valueHi
    derivative := derivativeBounds r c
    arcHi := cap
    intercept := c.intercept }

def check (r cap : ℚ) (c : Certificate) : Bool :=
  Exact.Interval.RationalTrig.checkCosTurn (c.reference / 2) c.cosRef.lo c.cosRef.hi &&
  Exact.Interval.RationalTrig.checkSinTurn (c.reference / 2) c.sinRef.lo c.sinRef.hi &&
  Exact.Interval.RationalTrig.checkSinTurn (c.valueHi / 2) c.sinValue.lo c.sinValue.hi &&
  decide (0 < c.reference ∧ c.reference < 1 / 2 ∧
    c.sinRef.hi < r ∧
    CheckSqrt (radialRadicand r c) c.rootRadial ∧
    CheckSqrt (outerRadicand r c) c.rootOuter ∧
    0 < (outerDistance r c).lo ∧ 0 < c.rootRadial.lo ∧ 0 < c.rootOuter.lo ∧
    0 < (denominator r c).lo ∧
    0 ≤ (argument r c).lo ∧ (argument r c).hi ≤ 1 ∧
    0 ≤ c.valueHi ∧ c.valueHi ≤ 1 / 2 ∧ (argument r c).hi ≤ c.sinValue.lo) &&
  DiskCovering.Energy.SupportCapacity.TangentSupport.check (tangent r cap c)

theorem sin_pi_contains (a : ℚ) (b : Bounds)
    (h : Exact.Interval.RationalTrig.checkSinTurn (a / 2) b.lo b.hi = true) :
    Contains b (Real.sin (Real.pi * (a : ℝ))) := by
  have hh := Exact.Interval.RationalTrig.sinTurnBounds_sound (a / 2) b.lo b.hi h
  have heq : 2 * Real.pi * ((a / 2 : ℚ) : ℝ) = Real.pi * (a : ℝ) := by
    push_cast
    ring
  simpa only [heq, Contains] using hh

theorem cos_pi_contains (a : ℚ) (b : Bounds)
    (h : Exact.Interval.RationalTrig.checkCosTurn (a / 2) b.lo b.hi = true) :
    Contains b (Real.cos (Real.pi * (a : ℝ))) := by
  have hh := Exact.Interval.RationalTrig.cosTurnBounds_sound (a / 2) b.lo b.hi h
  have heq : 2 * Real.pi * ((a / 2 : ℚ) : ℝ) = Real.pi * (a : ℝ) := by
    push_cast
    ring
  simpa only [heq, Contains] using hh

theorem arc_cap_of_sin {r cap : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (hcap₀ : 0 ≤ cap) (hcap₁ : cap ≤ 1 / 2)
    (hsin : r ≤ Real.sin (Real.pi * cap)) :
    Real.arcsin r / Real.pi ≤ cap := by
  have htheta : Real.pi * cap ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [mul_comm cap]
  exact (Real.arcsin_le_iff_le_sin hr htheta).mpr hsin

theorem reference_interior {r a shi : ℚ} (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) ≤ 2 / 7)
    (ha : 0 < a) (ha' : a < 1 / 2) (hs : shi < r)
    (hsin : Real.sin (Real.pi * (a : ℝ)) ≤ (shi : ℝ)) :
    (a : ℝ) ∈ interior (Set.Icc 0 (Real.arcsin (r : ℝ) / Real.pi)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have haR' : (a : ℝ) < 1 / 2 := by
    have h : (a : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast ha'
    simpa using h
  have hsR : (shi : ℝ) < (r : ℝ) := by exact_mod_cast hs
  have hdom : (r : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have htheta : Real.pi * (a : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have hlt : Real.pi * (a : ℝ) < Real.arcsin (r : ℝ) := by
    by_contra hh
    have hrev := (Real.arcsin_le_iff_le_sin hdom htheta).mp (le_of_not_gt hh)
    linarith
  rw [interior_Icc]
  refine ⟨haR, ?_⟩
  apply (lt_div_iff₀ Real.pi_pos).mpr
  nlinarith

structure PointFacts (r : ℚ) (c : Certificate) : Prop where
  sin_mem : Contains c.sinRef (Real.sin (Real.pi * (c.reference : ℝ)))
  cos_mem : Contains c.cosRef (Real.cos (Real.pi * (c.reference : ℝ)))
  radial_root_mem : Contains c.rootRadial
    (Real.sqrt ((r : ℝ) ^ 2 - Real.sin (Real.pi * (c.reference : ℝ)) ^ 2))
  radial_mem : Contains (distance r c) (radial (r : ℝ) (c.reference : ℝ))
  outer_root_mem : Contains c.rootOuter
    (Real.sqrt ((radial (r : ℝ) (c.reference : ℝ) - (offset c : ℝ)) ^ 2 - (numerator c : ℝ) ^ 2))
  reference_mem : (c.reference : ℝ) ∈ interior (Set.Icc 0 (Real.arcsin (r : ℝ) / Real.pi))
  value_le : outer (numerator c : ℝ)
    (radial (r : ℝ) (c.reference : ℝ) - (offset c : ℝ)) ≤ (c.valueHi : ℝ)
  derivative_mem : Contains (derivativeBounds r c)
    (outerFirst (numerator c : ℝ) (radial (r : ℝ) (c.reference : ℝ) - (offset c : ℝ)) *
      radialFirst (r : ℝ) (c.reference : ℝ))

theorem point_sound {r cap : ℚ} (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) ≤ 2 / 7)
    (c : Certificate) (hc : check r cap c = true) : PointFacts r c := by
  have hh := hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
  rcases hh with ⟨hcos, hsin, hsinValue, ha, ha', hsinU, hqCheck, hwCheck, hzpos, hqpos,
    hwpos, hdenpos, harglo, harghi, hvalo, hvalhi, hvalsin, _htangent⟩
  let a : ℝ := c.reference
  let s : ℝ := Real.sin (Real.pi * a)
  let co : ℝ := Real.cos (Real.pi * a)
  let q : ℝ := Real.sqrt ((r : ℝ) ^ 2 - s ^ 2)
  let t : ℝ := radial (r : ℝ) a
  let z : ℝ := t - (offset c : ℝ)
  let b : ℝ := numerator c
  let w : ℝ := Real.sqrt (z ^ 2 - b ^ 2)
  have hs : Contains c.sinRef s := sin_pi_contains c.reference c.sinRef hsin
  have hco : Contains c.cosRef co := cos_pi_contains c.reference c.cosRef hcos
  have hqrad : Contains (radialRadicand r c) ((r : ℝ) ^ 2 - s ^ 2) := by
    have hu2 : Contains (pointBounds (r ^ 2)) ((r : ℝ) ^ 2) := by
      rw [← Rat.cast_pow]
      exact pointBounds_contains (r ^ 2)
    unfold radialRadicand
    simpa only [pow_two] using subBounds_contains hu2 (mulBounds_contains hs hs)
  have hq : Contains c.rootRadial q := Exact.Interval.sqrt hqCheck hqrad
  have ht : Contains (distance r c) t := by
    have hh := scaleBounds_contains (subBounds_contains hco hq) r⁻¹
    simpa [distance, t, radial, DiskCovering.Energy.SupportCapacity.radialT, DiskCovering.Energy.SupportCapacity.outerRadius, DiskCovering.Energy.SupportCapacity.radialRoot,
      co, q, s, a, div_eq_mul_inv] using hh
  have hz : Contains (outerDistance r c) z :=
    subBounds_contains ht (pointBounds_contains (offset c))
  have hw : Contains c.rootOuter w := by
    apply Exact.Interval.sqrt hwCheck
    have hb2 : Contains (pointBounds (numerator c ^ 2)) (b ^ 2) := by
      change Contains (pointBounds (numerator c ^ 2)) ((numerator c : ℝ) ^ 2)
      rw [← Rat.cast_pow]
      exact pointBounds_contains (numerator c ^ 2)
    unfold outerRadicand
    simpa only [pow_two] using subBounds_contains (mulBounds_contains hz hz) hb2
  have harg : Contains (argument r c) (b / z) := by
    have hh := scaleBounds_contains (reciprocal_contains hzpos hz) (numerator c)
    simpa [argument, b, div_eq_mul_inv, mul_comm] using hh
  have hden : Contains (denominator r c) (z * w * q) :=
    mulBounds_contains (mulBounds_contains hz hw) hq
  have hd : Contains (derivativeBounds r c) (-b * s * t / (z * w * q)) := by
    have hh := negBounds_contains (mulBounds_contains
      (scaleBounds_contains (mulBounds_contains hs ht) (numerator c))
      (reciprocal_contains hdenpos hden))
    convert hh using 1 <;> try rfl
    simp only [b]
    ring
  have href := reference_interior hr hr' ha ha' hsinU hs.2
  have hvalue : outer b z ≤ (c.valueHi : ℝ) := by
    have hvalueSin := (sin_pi_contains c.valueHi c.sinValue hsinValue).1
    have hl : (0 : ℝ) ≤ (argument r c).lo := by exact_mod_cast harglo
    have hu : ((argument r c).hi : ℝ) ≤ 1 := by exact_mod_cast harghi
    have hsinRel : ((argument r c).hi : ℝ) ≤ c.sinValue.lo := by exact_mod_cast hvalsin
    have hdom : b / z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [harg.1], harg.2.trans hu⟩
    have hv0 : (0 : ℝ) ≤ c.valueHi := by exact_mod_cast hvalo
    have hv1 : (c.valueHi : ℝ) ≤ 1 / 2 := by
      have h : (c.valueHi : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hvalhi
      simpa using h
    have htheta : Real.pi * (c.valueHi : ℝ) ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> nlinarith [Real.pi_pos]
    have hinv := (Real.arcsin_le_iff_le_sin hdom htheta).mpr
      (harg.2.trans (hsinRel.trans hvalueSin))
    unfold outer
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith
  have hz0 : z ≠ 0 := Exact.Interval.ne_zero (Or.inl hzpos) hz
  have hq0 : q ≠ 0 := Exact.Interval.ne_zero (Or.inl hqpos) hq
  have hw0 : w ≠ 0 := Exact.Interval.ne_zero (Or.inl hwpos) hw
  have hderivative : outerFirst b z * radialFirst (r : ℝ) a =
      -b * s * t / (z * w * q) := by
    dsimp [outerFirst, DiskCovering.Energy.SupportCapacity.radialFirst]
    change (-b / (Real.pi * z * w)) * (Real.pi * s * t / q) = _
    field_simp [hz0, hq0, hw0, Real.pi_ne_zero]
  have hd' : Contains (derivativeBounds r c) (outerFirst b z * radialFirst (r : ℝ) a) := by
    rwa [hderivative]
  exact ⟨hs, hco, hq, ht, hw, href, hvalue, hd'⟩

theorem check_sound {r cap : ℚ} (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) ≤ 2 / 7)
    (hcap : Real.arcsin (r : ℝ) / Real.pi ≤ (cap : ℝ))
    (c : Certificate) (hc : check r cap c = true) (a : ℝ)
    (ha : a ∈ Set.Icc 0 (Real.arcsin (r : ℝ) / Real.pi)) :
    (if c.repeated then repeated (r : ℝ) a else single (r : ℝ) a) +
      (c.price : ℝ) * a ≤ (c.intercept : ℝ) := by
  have hf := point_sound hr hr' c hc
  have htangent : DiskCovering.Energy.SupportCapacity.TangentSupport.check (tangent r cap c) = true := by
    simp only [check, Bool.and_eq_true] at hc
    exact hc.2
  have href := interior_subset hf.reference_mem
  cases hkind : c.repeated
  · have hval : single (r : ℝ) c.reference ≤ (c.valueHi : ℝ) := by
      simpa [single, numerator, offset, hkind] using hf.value_le
    have hd : Contains (derivativeBounds r c) (singleFirst (r : ℝ) c.reference) := by
      simpa [singleFirst, numerator, offset, hkind] using hf.derivative_mem
    have h := DiskCovering.Energy.SupportCapacity.TangentSupport.check_sound_on (tangent r cap c) htangent
      (single_concaveOn hr hr') href (fun _ hx => ⟨hx.1, hx.2.trans hcap⟩)
      hval hd (hasDerivAt_single hr hr' hf.reference_mem) a ha
    simpa [hkind, tangent] using h
  · have hval : repeated (r : ℝ) c.reference ≤ (c.valueHi : ℝ) := by
      simpa [repeated, numerator, offset, hkind] using hf.value_le
    have hd : Contains (derivativeBounds r c) (repeatedFirst (r : ℝ) c.reference) := by
      simpa [repeatedFirst, numerator, offset, hkind] using hf.derivative_mem
    have h := DiskCovering.Energy.SupportCapacity.TangentSupport.check_sound_on (tangent r cap c) htangent
      (repeated_concaveOn hr hr') href (fun _ hx => ⟨hx.1, hx.2.trans hcap⟩)
      hval hd (hasDerivAt_repeated hr hr' hf.reference_mem) a ha
    simpa [hkind, tangent] using h

/-- Use a common reference-point certificate in the caller's ordinary and
repeated owner arc functions at the same radial cutoff. -/
theorem check_sound_at {r cap : ℚ} {U : ℝ} {ordinary repeatedOwner : ℝ → ℝ}
    (hU : (r : ℝ) = U) (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) ≤ 2 / 7)
    (hcap : Real.arcsin U / Real.pi ≤ (cap : ℝ))
    (hOrdinary : ∀ a, single U a = ordinary a)
    (hRepeat : ∀ a, repeated U a = repeatedOwner a)
    (c : Certificate) (hc : check r cap c = true) (a : ℝ)
    (ha : a ∈ Set.Icc 0 (Real.arcsin U / Real.pi)) :
    (if c.repeated then repeatedOwner a else ordinary a) + (c.price : ℝ) * a ≤
      (c.intercept : ℝ) := by
  have hcap' : Real.arcsin (r : ℝ) / Real.pi ≤ (cap : ℝ) := by simpa only [hU] using hcap
  have ha' : a ∈ Set.Icc 0 (Real.arcsin (r : ℝ) / Real.pi) := by simpa only [hU] using ha
  simpa only [hU, hOrdinary a, hRepeat a] using check_sound hr hr' hcap' c hc a ha'

end DiskCovering.Energy.SupportCapacity.ScalarPointCertificate
