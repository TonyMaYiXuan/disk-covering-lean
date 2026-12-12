module

public import DiskCovering.N11.Root.DualClosureSemantics
meta import DiskCovering.N11.Root.DualClosureSemantics

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace DiskCovering.N11.Root.RootDualClosureActual11
open Geometry.Basic (length)


open DiskCovering.N11.Root.RootQuadraticTrace11 QuadraticTraceData.RootQuadraticTrace11
open Lower.Exact.QuadraticNorm
open Lower.Exact.QuadraticTraceCore
open Lower.Exact.DualNormClosure
open DiskCovering.N11.Root.RootQuadraticScale11
open Exact.Interval
open Exact.Root.BoundedPolynomialCircuit

/-! ### Exact root box and branch gates -/

def scaledEvalBounds (b : Exact.Interval.IntervalHorner.Bounds) : Bounds :=
  ⟨(b.lower : ℚ)/(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℚ),
    (b.upper : ℚ)/(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℚ)⟩

def invBounds (a : Bounds) : Bounds := ⟨a.hi⁻¹,a.lo⁻¹⟩

def divBounds (a b : Bounds) : Bounds := mulBounds a (invBounds b)

theorem invBounds_check {a : Bounds} (ha : a.hi < 0) :
    CheckInv a (invBounds a) := by
  refine ⟨Or.inr ha, ?_, ?_⟩ <;> simp [invBounds]

theorem divBounds_contains {a b : Bounds} {x y : ℝ}
    (hb : CheckInv b (invBounds b)) (ha : Contains a x) (hy : Contains b y) :
    Contains (divBounds a b) (x/y) := by
  have hi := Exact.Interval.inv hb hy
  have hm := Exact.Interval.mul (mulBounds_check a (invBounds b)) ha hi
  simpa [divBounds,div_eq_mul_inv] using hm

theorem scaledEvalBounds_contains {b : Exact.Interval.IntervalHorner.Bounds} {x : ℝ}
    (h : (b.lower : ℝ) ≤ (DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ)*x ∧
      (DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ)*x ≤ (b.upper : ℝ)) :
    Contains (scaledEvalBounds b) x := by
  have hsI : 0 < DiskCovering.N11.Root.RootCertificate11.intervalScale := DiskCovering.N11.Root.RootCertificate11.intervalScale_pos
  have hs : (0 : ℝ) < (DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) := by exact_mod_cast hsI
  simp only [scaledEvalBounds, Contains]
  constructor
  · push_cast
    exact (div_le_iff₀ hs).2 (by nlinarith [h.1])
  · push_cast
    exact (le_div_iff₀ hs).2 (by nlinarith [h.2])

def actualXNumeratorBounds : Bounds := scaledEvalBounds DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds
def actualBNumeratorBounds : Bounds := scaledEvalBounds DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds
def actualDerivativeBounds : Bounds := scaledEvalBounds DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds
def actualXBounds : Bounds := divBounds actualXNumeratorBounds
  (scaleBounds actualDerivativeBounds 1701)
def actualBBounds : Bounds := divBounds actualBNumeratorBounds
  (scaleBounds actualDerivativeBounds 105)
def actualRBounds : Bounds :=
  ⟨(DiskCovering.N11.Root.RootCertificate11.actual.lower : ℚ)/(DiskCovering.N11.Root.RootCertificate11.actual.denominator : ℚ),
    (DiskCovering.N11.Root.RootCertificate11.actual.upper : ℚ)/(DiskCovering.N11.Root.RootCertificate11.actual.denominator : ℚ)⟩

theorem actualDerivativeLowerNegative : actualDerivativeBounds.lo < 0 := by
  unfold actualDerivativeBounds scaledEvalBounds DiskCovering.N11.Root.RootCertificate11.actual
  apply div_neg_of_neg_of_pos
  · norm_num [CertificateData.RootCertificate11.Data.derivativeBounds]
  · exact_mod_cast DiskCovering.N11.Root.RootCertificate11.intervalScale_pos

theorem actualDerivativeUpperNegative : actualDerivativeBounds.hi < 0 := by
  unfold actualDerivativeBounds scaledEvalBounds DiskCovering.N11.Root.RootCertificate11.actual
  apply div_neg_of_neg_of_pos
  · norm_num [CertificateData.RootCertificate11.Data.derivativeBounds]
  · exact_mod_cast DiskCovering.N11.Root.RootCertificate11.intervalScale_pos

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
  have hxEval := DiskCovering.N11.Root.RootCertificate11.xEvaluation_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have hbEval := DiskCovering.N11.Root.RootCertificate11.bEvaluation_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have hdEval := DiskCovering.N11.Root.RootCertificate11.derivativeEvaluation_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have hxNum := scaledEvalBounds_contains hxEval
  have hbNum := scaledEvalBounds_contains hbEval
  have hd := scaledEvalBounds_contains hdEval
  have hdX : Contains (scaleBounds actualDerivativeBounds 1701)
      (1701 * Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) := by
    convert scaleBounds_contains hd (1701 : ℚ) using 1
    · rfl
    · norm_num [mul_comm]
  have hdB : Contains (scaleBounds actualDerivativeBounds 105)
      (105 * Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) := by
    convert scaleBounds_contains hd (105 : ℚ) using 1
    · rfl
    · norm_num [mul_comm]
  have hx := divBounds_contains
    (invBounds_check (scaleDerivativeBoundsNegative 1701 (by norm_num))) hxNum
    (by simpa [mul_comm] using hdX)
  have hb := divBounds_contains
    (invBounds_check (scaleDerivativeBoundsNegative 105 (by norm_num))) hbNum
    (by simpa [mul_comm] using hdB)
  have hR := DiskCovering.N11.Root.RootCertificate11.rootBox_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  refine ⟨?_, ?_, ?_⟩
  · simpa only [actualXBounds,actualXNumeratorBounds,candidateParameters,divBounds] using hx
  · simpa only [actualBBounds,actualBNumeratorBounds,candidateParameters,divBounds,Contains] using hb
  · change Contains actualRBounds inverseRadius
    simpa [actualRBounds,DiskCovering.N11.Root.RootCertificate11.intervalLower,DiskCovering.N11.Root.RootCertificate11.intervalUpper,
      Contains] using hR

theorem actualXBounds_nonnegative : 0 ≤ actualXBounds.lo := by
  native_decide

theorem actualBBounds_nonnegative : 0 ≤ actualBBounds.lo := by
  native_decide

theorem actualRBounds_nonnegative : 0 ≤ actualRBounds.lo := by
  unfold actualRBounds DiskCovering.N11.Root.RootCertificate11.actual
  apply div_nonneg
  · norm_num [DiskCovering.N11.Root.RootCertificate11.rootLowerInput]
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
  exact Exact.Interval.ne_zero hs (evalReal_actual_contains p)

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

/-! The finite tensor evaluator crosses into polynomial semantics once.
These operation equations use the existing conversion theorems rather than
unfolding the tensor algebra in the geometric proof. -/
theorem rawOfRow_atom (W : Poly) (prior : List Row)
    (value : DiskCovering.N11.Root.RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option DiskCovering.N11.Root.RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.atom, [], value, factor, atomValue⟩ =
      atomValue.map tripleMvPoly := by
  cases atomValue <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, Option.bind_none, Option.bind_some,
      Option.map_none, Option.map_some, cTripleToMv_triple]

theorem rawOfRow_neg (W : Poly) (prior : List Row) (i : ℕ)
    (value : DiskCovering.N11.Root.RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option DiskCovering.N11.Root.RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.neg, [i], value, factor, atomValue⟩ =
      (prior[i]?).map (fun t => rawNeg (tripleMvPoly t.value)) := by
  cases hi : prior[i]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_neg,
      cTripleToMv_triple]

theorem rawOfRow_add (W : Poly) (prior : List Row) (i j : ℕ)
    (value : DiskCovering.N11.Root.RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option DiskCovering.N11.Root.RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.add, [i,j], value, factor, atomValue⟩ =
      match prior[i]?, prior[j]? with
      | some t, some u => some (rawAdd (tripleMvPoly t.value) (tripleMvPoly u.value))
      | _, _ => none := by
  cases hi : prior[i]? <;> cases hj : prior[j]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, hj, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_add,
      cTripleToMv_triple]

theorem rawOfRow_mul (W : Poly) (prior : List Row) (i j : ℕ)
    (value : DiskCovering.N11.Root.RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option DiskCovering.N11.Root.RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.mul, [i,j], value, factor, atomValue⟩ =
      match prior[i]?, prior[j]? with
      | some t, some u => some (rawMul (polyMvPoly W) (tripleMvPoly t.value) (tripleMvPoly u.value))
      | _, _ => none := by
  cases hi : prior[i]? <;> cases hj : prior[j]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, hj, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_mul,
      cTripleToMv_triple, polyCPoly_toMv]

theorem rawOfRow_inverse (W : Poly) (prior : List Row) (i : ℕ)
    (value : DiskCovering.N11.Root.RootQuadraticTrace11.Triple) (factor : Poly) (atomValue : Option DiskCovering.N11.Root.RootQuadraticTrace11.Triple) :
    rawOfRow W prior ⟨.inverse, [i], value, factor, atomValue⟩ =
      (prior[i]?).map (fun t => rawInverse (polyMvPoly W) (tripleMvPoly t.value)) := by
  cases hi : prior[i]? <;>
    simp only [rawOfRow, rawOfRowC, bind, pure, getInput, hi, Option.bind_none,
      Option.bind_some, Option.map_none, Option.map_some, cTripleToMv_inverse,
      cTripleToMv_triple, polyCPoly_toMv]

theorem actual_semantic_row (direction : Fin 2) (row : Row) (step : RecipeStep)
    (prior : List Row) (env : List (Row × Jet))
    (hrowmem : row ∈ actualRows)
    (hwell : recipeStepWellFormed step = true)
    (hmatch : rowRecipeMatches row step = true)
    (htrace : rowArithmeticCheck traceW prior row = true)
    (hprefix : prior = env.map Prod.fst)
    (hrep : PrefixRepresents (DiskCovering.N11.Root.RootJet11.actual direction)
      (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction)) env) :
    Lower.Exact.QuadraticTraceCore.Represents
      (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction))
      (recipeStepValue (DiskCovering.N11.Root.RootJet11.actual direction) (env.map Prod.snd) step)
      (evalTripleJet (DiskCovering.N11.Root.RootJet11.actual direction) row.value) := by
  let z := DiskCovering.N11.Root.RootJet11.actual direction
  have hz : z.Regular := DiskCovering.N11.Root.RootJet11.actual_regularity direction
  have hw : RootQuadraticScale11.Chart.extensionRoot z ^ 2 =
      evalMPoly (polyMvPoly traceW) z.x z.b z.R := by
    calc
      _ = RootQuadraticScale11.Chart.extensionSquare z :=
        RootQuadraticScale11.Chart.extensionRoot_sq z hz
      _ = evalMPolyOfTerms traceW z.x z.b z.R := (traceW_eval_extension z).symm
      _ = evalMPoly (polyMvPoly traceW) z.x z.b z.R := rfl
  have hden := all_actual_row_denominators_nonzero row hrowmem
  have hfactor : (evalMPolyOfTerms row.factor z.x z.b z.R).fst ≠ 0 := by
    change (evalMPolyOfTerms row.factor (DiskCovering.N11.Root.RootJet11.actual direction).x
      (DiskCovering.N11.Root.RootJet11.actual direction).b (DiskCovering.N11.Root.RootJet11.actual direction).R).fst ≠ 0
    rw [actualEval_fst row.factor direction]
    exact hden.2
  have hnormD : (evalMPolyOfTerms row.value.D z.x z.b z.R).fst ≠ 0 := by
    change (evalMPolyOfTerms row.value.D (DiskCovering.N11.Root.RootJet11.actual direction).x
      (DiskCovering.N11.Root.RootJet11.actual direction).b (DiskCovering.N11.Root.RootJet11.actual direction).R).fst ≠ 0
    rw [actualEval_fst row.value.D direction]
    exact hden.1
  rcases rowArithmeticCheck_unwrap z traceW prior row htrace with
    ⟨raw,hraw,heq⟩
  have hrawD : (evalCoreTriple z raw).D.fst ≠ 0 := by
    rw [heq]
    simp only [TrivSqZeroExt.fst_mul]
    exact mul_ne_zero hfactor hnormD
  have hfields := rowRecipe_fields hmatch
  rcases row with ⟨op,inputs,value,factor,atomValue⟩
  rcases step with ⟨sop,sinputs,satom,satomTriple⟩
  have hop : op = sop := hfields.1
  have hin : inputs = sinputs := hfields.2
  subst sop
  subst sinputs
  have hrawRep : Lower.Exact.QuadraticTraceCore.Represents
      (RootQuadraticScale11.Chart.extensionRoot z)
      (recipeStepValue z (env.map Prod.snd) ⟨op,inputs,satom,satomTriple⟩)
      (evalCoreTriple z raw) := by
    cases op with
    | atom =>
      cases inputs with
      | nil =>
        cases atomValue with
        | none =>
            simp [rawOfRow_atom] at hraw
        | some atomTriple =>
            cases satom with
            | none => simp [recipeStepWellFormed] at hwell
            | some a =>
                have hatom : tripleEq (recipeAtomTriple a) atomTriple = true := by
                  simpa [rowRecipeMatches] using hmatch
                have hpoly := tripleEq_sound hatom
                have heval := evalTripleJet_eq_of_mvEq z hpoly
                have hrawEq : raw = tripleMvPoly atomTriple := by
                  have he : some (tripleMvPoly atomTriple) = some raw := by
                    simpa [rawOfRow_atom] using hraw
                  injection he with heq
                  exact heq.symm
                have hrawEval : evalCoreTriple z raw =
                    evalTripleJet z (recipeAtomTriple a) := by
                  rw [hrawEq,evalCoreTriple_terms]
                  exact heval.symm
                rw [show recipeStepValue z (env.map Prod.snd)
                    ⟨.atom,[],some a,satomTriple⟩ = atomJetValue z a by rfl,
                  hrawEval]
                exact atomSemanticRepresents z hz a
      | cons i rest => simp [recipeStepWellFormed] at hwell
    | neg =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil =>
          cases hp : prior[i]? with
          | none => simp [rawOfRow_neg,hp] at hraw
          | some previous =>
            obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
              (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
            have hrawEq : raw = rawNeg (tripleMvPoly previous.value) := by
              have he : some (rawNeg (tripleMvPoly previous.value)) = some raw := by
                simpa [rawOfRow_neg,hp] using hraw
              injection he with heq
              exact heq.symm
            have hrawEval : evalCoreTriple z raw =
                Lower.Exact.QuadraticTraceCore.negTriple (evalTripleJet z previous.value) := by
              rw [hrawEq,rawNeg,evalCoreTriple_neg,evalCoreTriple_terms]
            have hout : recipeStepValue z (env.map Prod.snd)
                ⟨.neg,[i],satom,satomTriple⟩ = -v := by
              simp [recipeStepValue,hval]
            rw [hout,hrawEval]
            exact Lower.Exact.QuadraticTraceCore.represents_neg hprev
        | cons j rest => simp [recipeStepWellFormed] at hwell
    | add =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil => simp [recipeStepWellFormed] at hwell
        | cons j rest =>
          cases rest with
          | nil =>
            cases hp : prior[i]? with
            | none => simp [rawOfRow_add,hp] at hraw
            | some previous =>
              cases hq : prior[j]? with
              | none => simp [rawOfRow_add,hp,hq] at hraw
              | some other =>
                obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
                obtain ⟨u,hu,hother,hvalOther⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep j other hq
                have hrawEq : raw = rawAdd (tripleMvPoly previous.value)
                    (tripleMvPoly other.value) := by
                  have he : some (rawAdd (tripleMvPoly previous.value)
                      (tripleMvPoly other.value)) = some raw := by
                    simpa [rawOfRow_add,hp,hq] using hraw
                  injection he with heq
                  exact heq.symm
                have hrawEval : evalCoreTriple z raw =
                    Lower.Exact.QuadraticTraceCore.addTriple
                      (evalTripleJet z previous.value) (evalTripleJet z other.value) := by
                  rw [hrawEq,rawAdd,evalCoreTriple_add,evalCoreTriple_terms,evalCoreTriple_terms]
                have hout : recipeStepValue z (env.map Prod.snd)
                    ⟨.add,[i,j],satom,satomTriple⟩ = v+u := by
                  simp [recipeStepValue,hval,hvalOther]
                rw [hout,hrawEval]
                exact Lower.Exact.QuadraticTraceCore.represents_add hprev hother
          | cons k rest => simp [recipeStepWellFormed] at hwell
    | mul =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil => simp [recipeStepWellFormed] at hwell
        | cons j rest =>
          cases rest with
          | nil =>
            cases hp : prior[i]? with
            | none => simp [rawOfRow_mul,hp] at hraw
            | some previous =>
              cases hq : prior[j]? with
              | none => simp [rawOfRow_mul,hp,hq] at hraw
              | some other =>
                obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
                obtain ⟨u,hu,hother,hvalOther⟩ := input_semantics z
                  (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep j other hq
                have hrawEq : raw = rawMul (polyMvPoly traceW)
                    (tripleMvPoly previous.value) (tripleMvPoly other.value) := by
                  have he : some (rawMul (polyMvPoly traceW)
                      (tripleMvPoly previous.value) (tripleMvPoly other.value)) = some raw := by
                    simpa [rawOfRow_mul,hp,hq] using hraw
                  injection he with heq
                  exact heq.symm
                have hrawEval : evalCoreTriple z raw =
                    Lower.Exact.QuadraticTraceCore.mulTriple
                      (evalMPoly (polyMvPoly traceW) z.x z.b z.R)
                      (evalTripleJet z previous.value) (evalTripleJet z other.value) := by
                  rw [hrawEq,rawMul,evalCoreTriple_mul,evalCoreTriple_terms,evalCoreTriple_terms]
                have hout : recipeStepValue z (env.map Prod.snd)
                    ⟨.mul,[i,j],satom,satomTriple⟩ = v*u := by
                  simp [recipeStepValue,hval,hvalOther]
                rw [hout,hrawEval]
                exact Lower.Exact.QuadraticTraceCore.represents_mul hw hprev hother
          | cons k rest => simp [recipeStepWellFormed] at hwell
    | inverse =>
      cases inputs with
      | nil => simp [recipeStepWellFormed] at hwell
      | cons i rest =>
        cases rest with
        | nil =>
          cases hp : prior[i]? with
          | none => simp [rawOfRow_inverse,hp] at hraw
          | some previous =>
            obtain ⟨v,hv,hprev,hval⟩ := input_semantics z
              (RootQuadraticScale11.Chart.extensionRoot z) prior env hprefix hrep i previous hp
            have hrawEq : raw = rawInverse (polyMvPoly traceW)
                (tripleMvPoly previous.value) := by
              have he : some (rawInverse (polyMvPoly traceW)
                  (tripleMvPoly previous.value)) = some raw := by
                simpa [rawOfRow_inverse,hp] using hraw
              injection he with heq
              exact heq.symm
            have hrawEval : evalCoreTriple z raw =
                Lower.Exact.QuadraticTraceCore.inverseTriple
                  (evalMPoly (polyMvPoly traceW) z.x z.b z.R)
                  (evalTripleJet z previous.value) := by
              rw [hrawEq,rawInverse,evalCoreTriple_inverse,evalCoreTriple_terms]
            have hn :
                (Lower.Exact.QuadraticTraceCore.inverseTriple
                  (evalMPoly (polyMvPoly traceW) z.x z.b z.R)
                  (evalTripleJet z previous.value)).D.fst ≠ 0 := by
              rw [← hrawEval]
              exact hrawD
            have hout : recipeStepValue z (env.map Prod.snd)
                ⟨.inverse,[i],satom,satomTriple⟩ = v⁻¹ := by
              simp [recipeStepValue,hval]
            rw [hout,hrawEval]
            exact Lower.Exact.QuadraticTraceCore.represents_inverse_dual hw hprev hn
        | cons j rest => simp [recipeStepWellFormed] at hwell
  have hA := congrArg
    (fun t : Lower.Exact.QuadraticTraceCore.Triple Jet => t.A) heq
  have hC := congrArg
    (fun t : Lower.Exact.QuadraticTraceCore.Triple Jet => t.C) heq
  have hD := congrArg
    (fun t : Lower.Exact.QuadraticTraceCore.Triple Jet => t.D) heq
  exact Lower.Exact.QuadraticTraceCore.represents_cancel_dual hrawRep hA hC hD hfactor

theorem rows_represent_aux (direction : Fin 2) :
    ∀ (rows : List Row) (steps : List RecipeStep) (prior : List Row)
      (env : List (Row × Jet)),
      traceCheckAux traceW rows prior = true →
      recipeCheckAux rows steps = true →
      steps.all recipeStepWellFormed = true →
      (∀ row, row ∈ rows → row ∈ actualRows) →
      prior = env.map Prod.fst →
      PrefixRepresents (DiskCovering.N11.Root.RootJet11.actual direction)
        (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction)) env →
      PrefixRepresents (DiskCovering.N11.Root.RootJet11.actual direction)
        (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction))
        (runRows (DiskCovering.N11.Root.RootJet11.actual direction) rows steps env) := by
  intro rows
  induction rows with
  | nil =>
      intro steps prior env htrace hrecipe hwell hsub hprefix hrep
      cases steps with
      | nil => simpa [runRows] using hrep
      | cons step steps => simp [recipeCheckAux] at hrecipe
  | cons row rows ih =>
      intro steps prior env htrace hrecipe hwell hsub hprefix hrep
      cases steps with
      | nil => simp [recipeCheckAux] at hrecipe
      | cons step steps =>
        have htraceParts : rowArithmeticCheck traceW prior row = true ∧
            traceCheckAux traceW rows (prior ++ [row]) = true := by
          simpa only [traceCheckAux,Bool.and_eq_true_eq_eq_true_and_eq_true] using htrace
        have hrecipeParts : rowRecipeMatches row step = true ∧
            recipeCheckAux rows steps = true := by
          simpa only [recipeCheckAux,Bool.and_eq_true_eq_eq_true_and_eq_true] using hrecipe
        have hwellParts : recipeStepWellFormed step = true ∧
            steps.all recipeStepWellFormed = true := by
          change (recipeStepWellFormed step && steps.all recipeStepWellFormed) = true at hwell
          simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using hwell
        have hstepWell : recipeStepWellFormed step = true := hwellParts.1
        have hsubTail : ∀ r, r ∈ rows → r ∈ actualRows := by
          intro r hr
          exact hsub r (List.mem_cons_of_mem row hr)
        have hprefixRow : row ∈ actualRows := hsub row (by simp)
        let value := recipeStepValue (DiskCovering.N11.Root.RootJet11.actual direction)
          (env.map Prod.snd) step
        have hrowRep := actual_semantic_row direction row step prior env
          hprefixRow hstepWell hrecipeParts.1 htraceParts.1 hprefix hrep
        have hrep' : PrefixRepresents (DiskCovering.N11.Root.RootJet11.actual direction)
            (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction))
            (env ++ [(row,value)]) := by
          intro entry he
          rcases List.mem_append.mp he with hold | hnew
          · exact hrep entry hold
          · have heq : entry = (row,value) := List.mem_singleton.mp hnew
            subst entry
            exact hrowRep
        have hprefix' : prior ++ [row] = (env ++ [(row,value)]).map Prod.fst := by
          rw [List.map_append,hprefix]
          simp
        exact ih steps (prior ++ [row]) (env ++ [(row,value)])
          htraceParts.2 hrecipeParts.2
          hwellParts.2
          hsubTail hprefix' hrep'

theorem actual_rows_represent (direction : Fin 2) :
    PrefixRepresents (DiskCovering.N11.Root.RootJet11.actual direction)
      (RootQuadraticScale11.Chart.extensionRoot (DiskCovering.N11.Root.RootJet11.actual direction))
      (runRows (DiskCovering.N11.Root.RootJet11.actual direction) actualRows expectedRecipe.toList []) := by
  let z := DiskCovering.N11.Root.RootJet11.actual direction
  have hz : z.Regular := DiskCovering.N11.Root.RootJet11.actual_regularity direction
  have hw : RootQuadraticScale11.Chart.extensionRoot z ^ 2 =
      evalMPoly (polyMvPoly traceW) z.x z.b z.R := by
    calc
      _ = RootQuadraticScale11.Chart.extensionSquare z :=
        RootQuadraticScale11.Chart.extensionRoot_sq z hz
      _ = evalMPolyOfTerms traceW z.x z.b z.R := (traceW_eval_extension z).symm
      _ = evalMPoly (polyMvPoly traceW) z.x z.b z.R := rfl
  have htr := actual_trace_and_recipe
  have hprefix : ([] : List Row) = ([] : List (Row × Jet)).map Prod.fst := rfl
  have hrep : PrefixRepresents z (RootQuadraticScale11.Chart.extensionRoot z) [] := by
    intro entry hempty
    simp at hempty
  have h := rows_represent_aux direction actualRows expectedRecipe.toList [] []
    htr.1
    htr.2
    expectedRecipe_wellFormed
    (by intro row hrow; exact hrow)
    hprefix hrep
  exact h


/-- Retrieve a pair using only its two projected lookups. Instantiating this
lemma does not unfold the concrete 104-row environment. -/
theorem get?_pair_of_maps {α β : Type*} {env : List (α × β)} {i : ℕ}
    {a : α} {b : β} (ha : (env.map Prod.fst)[i]? = some a)
    (hb : (env.map Prod.snd)[i]? = some b) : env[i]? = some (a,b) := by
  rw [get?_map] at ha hb
  cases he : env[i]? with
  | none => simp [he] at ha
  | some entry =>
      have hfst : entry.1 = a := by simpa only [he, Option.map_some, Option.some.injEq] using ha
      have hsnd : entry.2 = b := by simpa only [he, Option.map_some, Option.some.injEq] using hb
      rw [← hfst, ← hsnd]

theorem actual_final_pair_mem (direction : Fin 2) :
    ∃ row, row ∈ actualRows ∧ row.value = finalTriple ∧
      (row,recipeResult (DiskCovering.N11.Root.RootJet11.actual direction)) ∈
        runRows (DiskCovering.N11.Root.RootJet11.actual direction) actualRows expectedRecipe.toList [] := by
  rcases actual_final_row_get with ⟨row,hrow,hrowValue⟩
  let z := DiskCovering.N11.Root.RootJet11.actual direction
  rcases recipeResult_get z with ⟨value,hvalue,hresult⟩
  have hlen : actualRows.length = expectedRecipe.toList.length := by
    rw [actualRows_length,expectedRecipe_length]
  let env := runRows (DiskCovering.N11.Root.RootJet11.actual direction) actualRows expectedRecipe.toList []
  have hfst : env.map Prod.fst = actualRows :=
    runRows_fst_eq (DiskCovering.N11.Root.RootJet11.actual direction) actualRows expectedRecipe.toList [] hlen
  have hsnd : env.map Prod.snd = recipeValues z :=
    runRows_snd_eq (DiskCovering.N11.Root.RootJet11.actual direction) actualRows expectedRecipe.toList [] hlen
  have hfstGet : (env.map Prod.fst)[expectedFinalIndex]? = some row := by
    rw [hfst]
    exact hrow
  have hsndGet : (env.map Prod.snd)[expectedFinalIndex]? = some (recipeResult z) := by
    rw [hsnd,hvalue,hresult]
  have hentry : env[expectedFinalIndex]? = some (row,recipeResult z) :=
    get?_pair_of_maps hfstGet hsndGet
  exact ⟨row, memOfGetSome hrow, hrowValue, memOfGetSome hentry⟩
end DiskCovering.N11.Root.RootDualClosureActual11
