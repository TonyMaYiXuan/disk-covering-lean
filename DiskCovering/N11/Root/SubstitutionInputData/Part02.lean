module

public import DiskCovering.N11.Root.SubstitutionCommonInput
public import DiskCovering.N11.Root.SubstitutionPow2Eval

@[expose] public section

namespace DiskCovering.N11.Root.SubstitutionInputData.Part02

open DiskCovering.N11.Root.RootSubstitution11

open Exact.Root.BoundedPolynomialCircuit

def actualQuotient2 : List ℤ :=
  computeQuotFast inverseRadiusCoeffs commonA commonC commonD actualGroups 2 6839 5200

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

end DiskCovering.N11.Root.SubstitutionInputData.Part02
