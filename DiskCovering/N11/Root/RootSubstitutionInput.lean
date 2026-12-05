module

public import DiskCovering.N11.Root.RootSubstitutionCommonInput
public import DiskCovering.N11.Root.RootSubstitutionInput0Data
public import DiskCovering.N11.Root.RootSubstitutionInput1Data
public import DiskCovering.N11.Root.RootSubstitutionInput2Data

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Fixed source values for the canonical substitution certificate. -/

namespace DiskCovering.N11.RootSubstitution11

open BoundedPolynomialCircuit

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

end DiskCovering.N11.RootSubstitution11
