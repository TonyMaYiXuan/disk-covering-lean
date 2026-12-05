module

public import DiskCovering.N11.Root.RootDualClosureSemantics
meta import DiskCovering.N11.Root.RootDualClosureSemantics

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.RootDualClosureActual11

open DiskCovering.N11
open DiskCovering.N11.RootQuadraticTrace11
open DiskCovering.QuadraticNorm
open DiskCovering.QuadraticTraceCore
open DiskCovering.DualNormClosure
open DiskCovering.RootQuadraticScale11
open DiskCovering.Interval
open DiskCovering.BoundedPolynomialCircuit

/-! ### Exact root box and branch gates -/

def scaledEvalBounds (b : DiskCovering.IntervalHorner.Bounds) : Bounds :=
  ⟨(b.lower : ℚ)/(RootCertificate11.intervalScale : ℚ),
    (b.upper : ℚ)/(RootCertificate11.intervalScale : ℚ)⟩

def invBounds (a : Bounds) : Bounds := ⟨a.hi⁻¹,a.lo⁻¹⟩

def divBounds (a b : Bounds) : Bounds := mulBounds a (invBounds b)

theorem invBounds_check {a : Bounds} (ha : a.hi < 0) :
    CheckInv a (invBounds a) := by
  refine ⟨Or.inr ha, ?_, ?_⟩ <;> simp [invBounds]

theorem divBounds_contains {a b : Bounds} {x y : ℝ}
    (hb : CheckInv b (invBounds b)) (ha : Contains a x) (hy : Contains b y) :
    Contains (divBounds a b) (x/y) := by
  have hi := Interval.inv hb hy
  have hm := Interval.mul (mulBounds_check a (invBounds b)) ha hi
  simpa [divBounds,div_eq_mul_inv] using hm

theorem scaledEvalBounds_contains {b : DiskCovering.IntervalHorner.Bounds} {x : ℝ}
    (h : (b.lower : ℝ) ≤ (RootCertificate11.intervalScale : ℝ)*x ∧
      (RootCertificate11.intervalScale : ℝ)*x ≤ (b.upper : ℝ)) :
    Contains (scaledEvalBounds b) x := by
  have hsI : 0 < RootCertificate11.intervalScale := RootCertificate11.intervalScale_pos
  have hs : (0 : ℝ) < (RootCertificate11.intervalScale : ℝ) := by exact_mod_cast hsI
  simp only [scaledEvalBounds, Contains]
  constructor
  · push_cast
    exact (div_le_iff₀ hs).2 (by nlinarith [h.1])
  · push_cast
    exact (le_div_iff₀ hs).2 (by nlinarith [h.2])

def actualXNumeratorBounds : Bounds := scaledEvalBounds RootCertificate11.actual.xNumeratorBounds
def actualBNumeratorBounds : Bounds := scaledEvalBounds RootCertificate11.actual.bNumeratorBounds
def actualDerivativeBounds : Bounds := scaledEvalBounds RootCertificate11.actual.derivativeBounds
def actualXBounds : Bounds := divBounds actualXNumeratorBounds
  (scaleBounds actualDerivativeBounds 1701)
def actualBBounds : Bounds := divBounds actualBNumeratorBounds
  (scaleBounds actualDerivativeBounds 105)
def actualRBounds : Bounds :=
  ⟨(RootCertificate11.actual.lower : ℚ)/(RootCertificate11.actual.denominator : ℚ),
    (RootCertificate11.actual.upper : ℚ)/(RootCertificate11.actual.denominator : ℚ)⟩

theorem actualDerivativeLowerNegative : actualDerivativeBounds.lo < 0 := by
  unfold actualDerivativeBounds scaledEvalBounds RootCertificate11.actual
  apply div_neg_of_neg_of_pos
  · norm_num
  · exact_mod_cast RootCertificate11.intervalScale_pos

theorem actualDerivativeUpperNegative : actualDerivativeBounds.hi < 0 := by
  unfold actualDerivativeBounds scaledEvalBounds RootCertificate11.actual
  apply div_neg_of_neg_of_pos
  · norm_num
  · exact_mod_cast RootCertificate11.intervalScale_pos

theorem scaleDerivativeBoundsNegative (m : ℚ) (hm : 0 < m) :
    (scaleBounds actualDerivativeBounds m).hi < 0 := by
  simp only [scaleBounds,mulBounds,pointBounds]
  simp only [max_self]
  apply max_lt_iff.mpr
  constructor
  · exact mul_neg_of_neg_of_pos actualDerivativeLowerNegative hm
  · exact mul_neg_of_neg_of_pos actualDerivativeUpperNegative hm

theorem actualShapeBounds :
    Contains actualXBounds candidateParameters.x ∧
    Contains actualBBounds candidateParameters.b ∧
    Contains actualRBounds candidateParameters.R := by
  have hxEval := RootCertificate11.xEvaluation_of_check
    RootCertificate11.actual RootCertificate11.actual_check
  have hbEval := RootCertificate11.bEvaluation_of_check
    RootCertificate11.actual RootCertificate11.actual_check
  have hdEval := RootCertificate11.derivativeEvaluation_of_check
    RootCertificate11.actual RootCertificate11.actual_check
  have hxNum := scaledEvalBounds_contains hxEval
  have hbNum := scaledEvalBounds_contains hbEval
  have hd := scaledEvalBounds_contains hdEval
  have hdX : Contains (scaleBounds actualDerivativeBounds 1701)
      (1701 * IntervalHorner.eval (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) := by
    convert scaleBounds_contains hd (1701 : ℚ) using 1
    · rfl
    · norm_num [mul_comm]
  have hdB : Contains (scaleBounds actualDerivativeBounds 105)
      (105 * IntervalHorner.eval (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) := by
    convert scaleBounds_contains hd (105 : ℚ) using 1
    · rfl
    · norm_num [mul_comm]
  have hx := divBounds_contains
    (invBounds_check (scaleDerivativeBoundsNegative 1701 (by norm_num))) hxNum
    (by simpa [mul_comm] using hdX)
  have hb := divBounds_contains
    (invBounds_check (scaleDerivativeBoundsNegative 105 (by norm_num))) hbNum
    (by simpa [mul_comm] using hdB)
  have hR := RootCertificate11.rootBox_of_check
    RootCertificate11.actual RootCertificate11.actual_check
  refine ⟨?_, ?_, ?_⟩
  · simpa only [actualXBounds,actualXNumeratorBounds,candidateParameters,divBounds] using hx
  · simpa only [actualBBounds,actualBNumeratorBounds,candidateParameters,divBounds,Contains] using hb
  · change Contains actualRBounds inverseRadius
    simpa [actualRBounds,RootCertificate11.intervalLower,RootCertificate11.intervalUpper,
      Contains] using hR

theorem actualXBounds_nonnegative : 0 ≤ actualXBounds.lo := by
  native_decide

theorem actualBBounds_nonnegative : 0 ≤ actualBBounds.lo := by
  native_decide

theorem actualRBounds_nonnegative : 0 ≤ actualRBounds.lo := by
  unfold actualRBounds RootCertificate11.actual
  apply div_nonneg
  · norm_num [RootCertificate11.rootLowerInput]
  · exact Int.cast_nonneg (pow_nonneg (by decide : (0 : ℤ) ≤ 2) 1024)

def signCheck (p : Poly) : Bool :=
  let b := evalBounds p actualXBounds actualBBounds actualRBounds
  decide (0 < b.lo) || decide (b.hi < 0)

def actualDenominatorCheck : Bool := actualRows.all fun row =>
  signCheck row.value.D && signCheck row.factor

def actualBranchCheck : Bool :=
  decide (0 < (evalBounds finalTriple.A actualXBounds actualBBounds actualRBounds).lo) &&
  decide ((evalBounds finalTriple.C actualXBounds actualBBounds actualRBounds).hi < 0)

theorem actual_sign_checks : actualDenominatorCheck = true ∧ actualBranchCheck = true := by
  constructor <;> native_decide


theorem evalReal_actual_contains (p : Poly) :
    Contains (evalBounds p actualXBounds actualBBounds actualRBounds)
      (evalReal p candidateParameters.x candidateParameters.b candidateParameters.R) := by
  exact evalBounds_contains actualXBounds_nonnegative actualBBounds_nonnegative
    actualRBounds_nonnegative actualShapeBounds.1 actualShapeBounds.2.1 actualShapeBounds.2.2

theorem evalReal_ne_zero_of_signCheck (p : Poly) (h : signCheck p = true) :
    evalReal p candidateParameters.x candidateParameters.b candidateParameters.R ≠ 0 := by
  unfold signCheck at h
  let b := evalBounds p actualXBounds actualBBounds actualRBounds
  have hs : 0 < b.lo ∨ b.hi < 0 := by
    simpa [b,Bool.or_eq_true_eq_eq_true_or_eq_true,decide_eq_true_eq] using h
  exact Interval.ne_zero hs (evalReal_actual_contains p)

theorem all_actual_row_denominators_nonzero :
    ∀ row ∈ actualRows,
      evalReal row.value.D candidateParameters.x candidateParameters.b candidateParameters.R ≠ 0 ∧
      evalReal row.factor candidateParameters.x candidateParameters.b candidateParameters.R ≠ 0 := by
  have hall : ∀ row ∈ actualRows, (signCheck row.value.D && signCheck row.factor) = true := by
    simpa only [actualDenominatorCheck,List.all_eq_true] using actual_sign_checks.1
  intro row hrow
  have hs : signCheck row.value.D = true ∧ signCheck row.factor = true := by
    simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using hall row hrow
  exact ⟨evalReal_ne_zero_of_signCheck row.value.D hs.1,
    evalReal_ne_zero_of_signCheck row.factor hs.2⟩

theorem finalBranch :
    0 < evalReal finalTriple.A candidateParameters.x candidateParameters.b candidateParameters.R ∧
    evalReal finalTriple.C candidateParameters.x candidateParameters.b candidateParameters.R < 0 := by
  have hA := evalReal_actual_contains finalTriple.A
  have hC := evalReal_actual_contains finalTriple.C
  have ha : 0 < (evalBounds finalTriple.A actualXBounds actualBBounds actualRBounds).lo := by
    have hs : 0 < (evalBounds finalTriple.A actualXBounds actualBBounds actualRBounds).lo ∧
        (evalBounds finalTriple.C actualXBounds actualBBounds actualRBounds).hi < 0 := by
      simpa only [actualBranchCheck,Bool.and_eq_true_eq_eq_true_and_eq_true,
        decide_eq_true_eq] using actual_sign_checks.2
    exact hs.1
  have hc : (evalBounds finalTriple.C actualXBounds actualBBounds actualRBounds).hi < 0 := by
    have hs : 0 < (evalBounds finalTriple.A actualXBounds actualBBounds actualRBounds).lo ∧
        (evalBounds finalTriple.C actualXBounds actualBBounds actualRBounds).hi < 0 := by
      simpa only [actualBranchCheck,Bool.and_eq_true_eq_eq_true_and_eq_true,
        decide_eq_true_eq] using actual_sign_checks.2
    exact hs.2
  constructor
  · have ha' : (0 : ℝ) <
        ((evalBounds finalTriple.A actualXBounds actualBBounds actualRBounds).lo : ℝ) := by
      exact_mod_cast ha
    exact ha'.trans_le hA.1
  · have hc' :
        ((evalBounds finalTriple.C actualXBounds actualBBounds actualRBounds).hi : ℝ) < 0 := by
      exact_mod_cast hc
    exact hC.2.trans_lt hc'
end DiskCovering.N11.RootDualClosureActual11
