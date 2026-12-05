module

public import DiskCovering.N11.Root.RootSubstitutionCommonInput
public import DiskCovering.N11.Root.RootSubstitutionPow2Eval
public import DiskCovering.N11.Root.RootSubstitutionQuotient2Data

@[expose] public section

namespace DiskCovering.N11.RootSubstitution11

open BoundedPolynomialCircuit

def actualQuotient2 : List ℤ := quotient2

def actualResidueBound2 : Prop :=
  (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient2 2).bound < actualBase

def actualResidueEvaluation2 : Prop :=
  evalExprIntPow2 (residueExpr inverseRadiusCoeffs commonA commonC commonD actualGroups
    actualQuotient2 2) 6839 = 0

instance : Decidable actualResidueBound2 := by
  unfold actualResidueBound2
  infer_instance

instance : Decidable actualResidueEvaluation2 := by
  unfold actualResidueEvaluation2
  infer_instance

end DiskCovering.N11.RootSubstitution11
