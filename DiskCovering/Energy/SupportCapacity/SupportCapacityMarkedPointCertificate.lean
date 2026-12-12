module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedSupport
public import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate

@[expose] public section

/-!
# Reference certificates for the marked J and M capacities

The embedded ordinary certificate fixes the same reference angle and radial
distance.  The additional arccosine and derivative factors use that distance;
in particular no marked owner or origin vertex gets a second free radius.
-/

namespace DiskCovering.Energy.SupportCapacity.MarkedPointCertificate

open Exact.Interval
open DiskCovering.Energy.SupportCapacity.RadialCalculus DiskCovering.Energy.SupportCapacity.CapacityCalculus DiskCovering.Energy.SupportCapacity.MarkedCalculus

structure Certificate where
  double : Bool
  base : DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.Certificate
  price : ℚ
  intercept : ℚ
  acosHi : ℚ
  cosValue : Bounds
  acosRoot : Bounds

def argument (r : ℚ) (c : Certificate) : Bounds :=
  if c.double then
    addBounds (scaleBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base) (1 / 4))
      (scaleBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal
        (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base)) (3 / 4))
  else scaleBounds (subBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base)
    (pointBounds 1)) (1 / 2)

def argumentRadicand (r : ℚ) (c : Certificate) : Bounds :=
  subBounds (pointBounds 1) (mulBounds (argument r c) (argument r c))

def innerFirst (r : ℚ) (c : Certificate) : Bounds :=
  if c.double then
    scaleBounds (subBounds (pointBounds 1)
      (scaleBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal
        (mulBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base)
          (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base))) 3)) (1 / 4)
  else pointBounds (1 / 2)

def radialFirstBounds (r : ℚ) (c : Certificate) : Bounds :=
  mulBounds (mulBounds (mulBounds Exact.Interval.ScalarTrigInterval.piBounds c.base.sinRef)
    (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base))
    (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal c.base.rootRadial)

def acosFirstBounds (c : Certificate) : Bounds :=
  negBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal c.acosRoot)

def extraDerivative (r : ℚ) (c : Certificate) : Bounds :=
  mulBounds (mulBounds (mulBounds (acosFirstBounds c) (innerFirst r c))
    (radialFirstBounds r c)) (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal Exact.Interval.ScalarTrigInterval.piBounds)

def derivative (r : ℚ) (c : Certificate) : Bounds :=
  if c.double then extraDerivative r c
  else scaleBounds (addBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.derivativeBounds r c.base)
    (extraDerivative r c)) (1 / 2)

def valueHi (c : Certificate) : ℚ :=
  if c.double then c.acosHi + 1 / 6 else (c.base.valueHi + c.acosHi) / 2

def tangent (r cap : ℚ) (c : Certificate) : DiskCovering.Energy.SupportCapacity.TangentSupport.Certificate :=
  { reference := c.base.reference
    price := c.price
    valueHi := valueHi c
    derivative := derivative r c
    arcHi := cap
    intercept := c.intercept }

def check (r cap : ℚ) (c : Certificate) : Bool :=
  DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.check r cap c.base &&
  Exact.Interval.RationalTrig.checkCosTurn (c.acosHi / 2) c.cosValue.lo c.cosValue.hi &&
  decide (c.base.repeated = false ∧
    0 < (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base).lo ∧
    (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base).hi < 3 ∧
    0 < c.base.rootRadial.lo ∧
    0 < (mulBounds (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base)
      (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base)).lo ∧
    0 ≤ (argument r c).lo ∧ (argument r c).hi ≤ 1 ∧
    CheckSqrt (argumentRadicand r c) c.acosRoot ∧ 0 < c.acosRoot.lo ∧
    0 ≤ c.acosHi ∧ c.acosHi ≤ 1 / 2 ∧ c.cosValue.hi ≤ (argument r c).lo) &&
  DiskCovering.Energy.SupportCapacity.TangentSupport.check (tangent r cap c)

theorem base_checked {r cap : ℚ} {c : Certificate} (h : check r cap c = true) :
    DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.check r cap c.base = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1

private theorem acos_turn_upper {x : ℝ} {v : ℚ} (c : Bounds)
    (hc : Exact.Interval.RationalTrig.checkCosTurn (v / 2) c.lo c.hi = true)
    (hv0 : 0 ≤ v) (_hv1 : v ≤ 1 / 2)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hcos : (c.hi : ℝ) ≤ x) :
    Real.arccos x / Real.pi ≤ (v : ℝ) := by
  have hcos' := (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.cos_pi_contains v c hc).2.trans hcos
  have hv0R : (0 : ℝ) ≤ v := by exact_mod_cast hv0
  have htheta0 : 0 ≤ Real.pi * (v : ℝ) := mul_nonneg Real.pi_pos.le hv0R
  have harc : Real.arccos x ≤ Real.pi * (v : ℝ) := by
    by_contra hh
    have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi htheta0 (Real.arccos_le_pi x)
      (lt_of_not_ge hh)
    rw [Real.cos_arccos hx.1 hx.2] at hstrict
    linarith
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith

theorem check_sound {r cap : ℚ} (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) ≤ 2 / 7)
    (hcap : Real.arcsin (r : ℝ) / Real.pi ≤ (cap : ℝ))
    (c : Certificate) (hc : check r cap c = true)
    (x : ℝ) (hx : x ∈ markedDomain (r : ℝ)) :
    (if c.double then markedDouble (r : ℝ) x else markedSingle (r : ℝ) x) +
      (c.price : ℝ) * x ≤ (c.intercept : ℝ) := by
  have hh := hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
  rcases hh with ⟨hbase, hcos, hsingle, htpos, htHi, hqpos, htsqpos,
    harglo, harghi, hroot, hrootpos, hv0, hv1, hcosarg, htangent⟩
  have hf := DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.point_sound hr hr' c.base hbase
  let a : ℝ := c.base.reference
  let t : ℝ := radial (r : ℝ) a
  let arg : ℝ := if c.double then lensInner t else (t - 1) / 2
  let iFirst : ℝ := if c.double then lensInnerFirst t else 1 / 2
  have ht : Contains (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base) t := hf.radial_mem
  have harg : Contains (argument r c) arg := by
    cases hd : c.double
    · have hp := scaleBounds_contains
        (subBounds_contains ht (pointBounds_contains 1)) (1 / 2)
      simpa [argument, arg, hd, div_eq_mul_inv] using hp
    · have hp := addBounds_contains (scaleBounds_contains ht (1 / 4))
        (scaleBounds_contains (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal_contains htpos ht) (3 / 4))
      convert hp using 1
      · simp [argument, hd]
      · dsimp [arg, lensInner]
        simp only [hd, ite_true]
        ring
  have hiFirst : Contains (innerFirst r c) iFirst := by
    cases hd : c.double
    · simpa [innerFirst, iFirst, hd] using pointBounds_contains (1 / 2)
    · have hp := scaleBounds_contains
        (subBounds_contains (pointBounds_contains 1)
          (scaleBounds_contains (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal_contains htsqpos
            (mulBounds_contains ht ht)) 3)) (1 / 4)
      convert hp using 1
      · simp [innerFirst, hd]
      · dsimp [iFirst, lensInnerFirst]
        simp only [hd, ite_true]
        ring
  have hrootMem : Contains c.acosRoot (Real.sqrt (1 - arg ^ 2)) := by
    apply Exact.Interval.sqrt hroot
    simpa [argumentRadicand, pow_two] using subBounds_contains
      (pointBounds_contains 1) (mulBounds_contains harg harg)
  have hAFirst : Contains (acosFirstBounds c) (acosFirst arg) := by
    have hp := negBounds_contains (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal_contains hrootpos hrootMem)
    simpa [acosFirstBounds, acosFirst, div_eq_mul_inv] using hp
  have hTFirst : Contains (radialFirstBounds r c) (radialFirst (r : ℝ) a) := by
    have hp := mulBounds_contains
      (mulBounds_contains (mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hf.sin_mem) ht)
      (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal_contains hqpos hf.radial_root_mem)
    change Contains (radialFirstBounds r c)
      (Real.pi * Real.sin (Real.pi * a) * t / DiskCovering.Energy.SupportCapacity.radialRoot (r : ℝ) a)
    simpa only [radialFirstBounds, DiskCovering.Energy.SupportCapacity.radialRoot, div_eq_mul_inv] using hp
  have hextra : Contains (extraDerivative r c)
      (acosFirst arg * iFirst * radialFirst (r : ℝ) a / Real.pi) := by
    have hpi : 0 < Exact.Interval.ScalarTrigInterval.piBounds.lo := by norm_num [Exact.Interval.ScalarTrigInterval.piBounds]
    have hp := mulBounds_contains (mulBounds_contains
      (mulBounds_contains hAFirst hiFirst) hTFirst)
      (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.reciprocal_contains hpi Exact.Interval.ScalarTrigInterval.pi_contains)
    simpa [extraDerivative, div_eq_mul_inv] using hp
  have hFvalue : single (r : ℝ) a ≤ (c.base.valueHi : ℝ) := by
    simpa [single, DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.numerator, DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.offset,
      hsingle, a] using hf.value_le
  have hFderivative : Contains (DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.derivativeBounds r c.base)
      (singleFirst (r : ℝ) a) := by
    simpa [singleFirst, DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.numerator, DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.offset,
      hsingle, a] using hf.derivative_mem
  have hAvalue : Real.arccos arg / Real.pi ≤ (c.acosHi : ℝ) := by
    have hlo : (0 : ℝ) ≤ (argument r c).lo := by exact_mod_cast harglo
    have hhi : ((argument r c).hi : ℝ) ≤ 1 := by exact_mod_cast harghi
    have hcosargR : (c.cosValue.hi : ℝ) ≤ (argument r c).lo := by exact_mod_cast hcosarg
    exact acos_turn_upper c.cosValue hcos hv0 hv1
      ⟨by linarith [harg.1], harg.2.trans hhi⟩ (hcosargR.trans harg.1)
  have hT : radial (r : ℝ) a < 3 := by
    have hT' : ((DiskCovering.Energy.SupportCapacity.ScalarPointCertificate.distance r c.base).hi : ℝ) < 3 := by exact_mod_cast htHi
    exact ht.2.trans_lt hT'
  cases hdouble : c.double
  · have hd : Contains (derivative r c) (markedSingleFirst (r : ℝ) a) := by
      have hp := scaleBounds_contains (addBounds_contains hFderivative hextra) (1 / 2)
      convert hp using 1
      · simp [derivative, hdouble]
      · dsimp [markedSingleFirst, arg, iFirst]
        simp only [hdouble, Bool.false_eq_true, ite_false]
        ring
    have hv : markedSingle (r : ℝ) a ≤ ((valueHi c : ℚ) : ℝ) := by
      dsimp [markedSingle, valueHi]
      simp only [hdouble, Bool.false_eq_true, ite_false]
      push_cast
      have hA := hAvalue
      simp only [arg, hdouble, Bool.false_eq_true, ite_false] at hA
      linarith
    have hout := DiskCovering.Energy.SupportCapacity.MarkedSupport.single_line_of_point hr hr' (tangent r cap c) htangent hcap
      hf.reference_mem hT hv hd x hx
    simpa [tangent, hdouble] using hout
  · have hd : Contains (derivative r c) (markedDoubleFirst (r : ℝ) a) := by
      simpa [derivative, hdouble, markedDoubleFirst, arg, iFirst, t] using hextra
    have hv : markedDouble (r : ℝ) a ≤ ((valueHi c : ℚ) : ℝ) := by
      dsimp [markedDouble, valueHi]
      simp only [hdouble, ite_true]
      push_cast
      have hA := hAvalue
      simp only [arg, hdouble, ite_true] at hA
      linarith
    have hout := DiskCovering.Energy.SupportCapacity.MarkedSupport.double_line_of_point hr hr' (tangent r cap c) htangent hcap
      hf.reference_mem hT hv hd x hx
    simpa [tangent, hdouble] using hout

end DiskCovering.Energy.SupportCapacity.MarkedPointCertificate
