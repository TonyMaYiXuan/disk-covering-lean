module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N11.Lower.Classification.CensusCertificate
meta import DiskCovering.N11.Lower.Classification.CensusCertificate

@[expose] public section

/-! `actualCases` is a 54-entry function vector compiled before FastFin.
Initialising the survivors through that old function can consume the entire
gate run before checking a single graph. Recompile the original provider and
its closed consumers under the proved vector simplification. Every binding
below is `rfl`; no case, face or survivor list is copied or changed. -/
namespace DiskCovering.N11.Lower.Classification

def actualCasesRuntime11 : Fin 54 → Residual.ResidualGeometry.CaseData :=
  compiledBody% Residual.ResidualGeometry.actualCases

@[csimp] theorem actualCases_eq_runtime11 :
    Residual.ResidualGeometry.actualCases = actualCasesRuntime11 := rfl

def actualCaseListRuntime11 : List Residual.ResidualGeometry.CaseData :=
  compiledBody% actualCaseList11

@[csimp] theorem actualCaseList_eq_runtime11 :
    actualCaseList11 = actualCaseListRuntime11 := rfl

def actualSurvivors92Runtime11 : List CensusState11 :=
  compiledBody% actualSurvivors92

@[csimp] theorem actualSurvivors92_eq_runtime11 :
    actualSurvivors92 = actualSurvivors92Runtime11 := rfl

def actualSurvivors101Runtime11 : List CensusState11 :=
  compiledBody% actualSurvivors101

@[csimp] theorem actualSurvivors101_eq_runtime11 :
    actualSurvivors101 = actualSurvivors101Runtime11 := rfl

end DiskCovering.N11.Lower.Classification
