module

public import DiskCovering.N11.Root.RootSubstitutionCommonInput
public import DiskCovering.N11.Root.RootSubstitutionPow2Eval
public import DiskCovering.N11.Root.RootSubstitutionQuotient0Data

@[expose] public section

namespace DiskCovering.N11.RootSubstitution11

open BoundedPolynomialCircuit

def actualQuotient0 : List ℤ := quotient0

def actualResidueBound0 : Prop :=
  (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient0 0).bound < actualBase

def actualResidueEvaluation0 : Prop :=
  evalExprIntPow2 (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient0 0) 6839 = 0

instance : Decidable actualResidueBound0 := by
  unfold actualResidueBound0
  infer_instance

instance : Decidable actualResidueEvaluation0 := by
  unfold actualResidueEvaluation0
  infer_instance

end DiskCovering.N11.RootSubstitution11
