module

public import DiskCovering.N11.Root.RootSubstitutionInput
public import DiskCovering.N11.Root.RootSubstitutionBoundGate
public import DiskCovering.N11.Root.RootSubstitutionEval0Data
public import DiskCovering.N11.Root.RootSubstitutionEval1Data
public import DiskCovering.N11.Root.RootSubstitutionEval2Data
public import DiskCovering.N11.Root.RootSubstitutionAssembly

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Aggregator and kernel acceptance gate for the canonical compressed root certificate.
The large group and quotient literals live in separate imported modules. -/

namespace DiskCovering.N11.RootSubstitution11
open BoundedPolynomialCircuit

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

end DiskCovering.N11.RootSubstitution11
