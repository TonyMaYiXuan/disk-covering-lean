module

public import DiskCovering.N11.Root.SubstitutionCommonInput
public import DiskCovering.N11.Root.SubstitutionPow2Eval

@[expose] public section

namespace DiskCovering.N11.Root.SubstitutionInputData.Part01

open DiskCovering.N11.Root.RootSubstitution11

open Exact.Root.BoundedPolynomialCircuit

def actualQuotient1 : List ℤ :=
  computeQuotFast inverseRadiusCoeffs commonA commonC commonD actualGroups 1 6839 5200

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

end DiskCovering.N11.Root.SubstitutionInputData.Part01
