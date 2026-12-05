module

public import DiskCovering.N11.Root.RootSubstitutionCommonInput
public import DiskCovering.N11.Root.RootSubstitutionPow2Eval
public import DiskCovering.N11.Root.RootSubstitutionQuotient1Data

@[expose] public section

namespace DiskCovering.N11.RootSubstitution11

open BoundedPolynomialCircuit

def actualQuotient1 : List ℤ := quotient1

def actualResidueBound1 : Prop :=
  (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient1 1).bound < actualBase

def actualResidueEvaluation1 : Prop :=
  evalExprIntPow2 (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient1 1) 6839 = 0

instance : Decidable actualResidueBound1 := by
  unfold actualResidueBound1
  infer_instance

instance : Decidable actualResidueEvaluation1 := by
  unfold actualResidueEvaluation1
  infer_instance

end DiskCovering.N11.RootSubstitution11
