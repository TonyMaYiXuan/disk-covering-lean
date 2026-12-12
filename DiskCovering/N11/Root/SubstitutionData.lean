module

public import DiskCovering.N11.Root.SubstitutionCommonInput
public import DiskCovering.N11.Root.SubstitutionPow2Eval
public import DiskCovering.N11.Root.SubstitutionInputData.Part00
meta import DiskCovering.N11.Root.SubstitutionInputData.Part00
public import DiskCovering.N11.Root.SubstitutionInputData.Part01
meta import DiskCovering.N11.Root.SubstitutionInputData.Part01
public import DiskCovering.N11.Root.SubstitutionInputData.Part02
meta import DiskCovering.N11.Root.SubstitutionInputData.Part02
public import DiskCovering.N11.Root.SubstitutionEvalData.Part00
public import DiskCovering.N11.Root.SubstitutionEvalData.Part01
public import DiskCovering.N11.Root.SubstitutionEvalData.Part02
meta import DiskCovering.N11.Root.SubstitutionEvalData.Part00
meta import DiskCovering.N11.Root.SubstitutionEvalData.Part01
meta import DiskCovering.N11.Root.SubstitutionEvalData.Part02

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Aggregator and kernel acceptance gate for the canonical compressed root certificate.
The large group and quotient literals live in separate imported modules. -/

namespace DiskCovering.N11.Root.RootSubstitution11
open SubstitutionInputData.Part00 SubstitutionInputData.Part01 SubstitutionInputData.Part02
open SubstitutionEvalData.Part00 SubstitutionEvalData.Part01 SubstitutionEvalData.Part02
open Exact.Root.BoundedPolynomialCircuit

def actualQuotient : Fin 3 → List ℤ := ![actualQuotient0, actualQuotient1, actualQuotient2]

def actualResidueBound (kind : Fin 3) : Prop :=
  (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    (actualQuotient kind) kind).bound < actualBase

def actualResidueEvaluation (kind : Fin 3) : Prop :=
  evalExprIntPow2 (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    (actualQuotient kind) kind) 6839 = 0

instance actualResidueBoundDecidable (kind : Fin 3) :
    Decidable (actualResidueBound kind) := by
  unfold actualResidueBound
  infer_instance

instance actualResidueEvaluationDecidable (kind : Fin 3) :
    Decidable (actualResidueEvaluation kind) := by
  unfold actualResidueEvaluation
  infer_instance

theorem actualBase_positive : 0 < actualBase :=
  pow_pos (by decide : 0 < (2 : ℕ)) 6839

theorem actualBounds_all : ∀ kind : Fin 3, actualResidueBound kind := by
  native_decide

/-! Assemble the three accepted equations before substituting large data.
This keeps kernel elaboration from trying to unfold decoded coefficients. -/
theorem checkPow2_of_three (p a c d : List ℤ) (groups : List Group)
    (q0 q1 q2 : List ℤ) (bits : ℕ)
    (bounds : ∀ kind : Fin 3,
      (residueExpr p a c d groups (![q0,q1,q2] kind) kind).bound < 2^bits)
    (h0 : evalExprIntPow2 (residueExpr p a c d groups q0 0) bits = 0)
    (h1 : evalExprIntPow2 (residueExpr p a c d groups q1 1) bits = 0)
    (h2 : evalExprIntPow2 (residueExpr p a c d groups q2 2) bits = 0) :
    checkPow2 p a c d groups ![q0,q1,q2] bits = true := by
  simp only [checkPow2, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨bounds, ?_⟩
  intro kind
  rw [evalResidueIntPow2_eq]
  fin_cases kind
  · exact h0
  · exact h1
  · exact h2

def actualCheck : Bool := checkPow2 inverseRadiusCoeffs commonA commonC commonD
  actualGroups actualQuotient 6839

/-- The fixed canonical certificate passes the original Lean Bool checker. -/
theorem actualCheck_eq_true : actualCheck = true :=
  checkPow2_of_three inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient0 actualQuotient1 actualQuotient2 6839 actualBounds_all
    actualEvaluation0 actualEvaluation1 actualEvaluation2

def ActualAcceptanceGoal : Prop := actualCheck = true

theorem characteristic_zero_of_actualCheck
    (h : ActualAcceptanceGoal) {K : Type*} [CommRing K] (r : K) (kind : Fin 3) :
    (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
      (actualQuotient kind) kind).evaluate r = 0 :=
  checkPow2_sound inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient 6839 h r kind

end DiskCovering.N11.Root.RootSubstitution11
