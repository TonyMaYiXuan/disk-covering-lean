module

public import DiskCovering.N11.Root.SubstitutionCommonInput
public import DiskCovering.N11.Root.SubstitutionPow2Eval

@[expose] public section

namespace DiskCovering.N11.Root.SubstitutionInputData.Part00

open DiskCovering.N11.Root.RootSubstitution11

open Exact.Root.BoundedPolynomialCircuit

def actualQuotient0 : List ℤ :=
  computeQuotFast inverseRadiusCoeffs commonA commonC commonD actualGroups 0 6839 5200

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

end DiskCovering.N11.Root.SubstitutionInputData.Part00
