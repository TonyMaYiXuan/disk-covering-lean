module

public import DiskCovering.N11.Root.QuadraticTraceFiniteBase
meta import DiskCovering.N11.Root.QuadraticTraceFiniteBase

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Root.RootDualClosureActual11

open DiskCovering.N11.Root.RootQuadraticTrace11 QuadraticTraceData.RootQuadraticTrace11

theorem actual_trace_check_gate : traceCheck traceW actualRows = true := by
  native_decide

theorem actual_recipe_check_gate : recipeCheck actualRows = true := by
  native_decide

theorem actual_trace_formula_gate : traceFormulaCheck = true := by
  native_decide

theorem actual_manifest_gate : actualManifestCheck = true := by
  decide

theorem actual_source_binding_gate : sourcePolynomialBindingCheck = true := by
  native_decide

theorem actual_norm_polynomial_gate : normPolynomialCheck = true := by
  native_decide

def actualFiniteCheck : Bool :=
  traceCheck traceW actualRows && recipeCheck actualRows &&
    traceFormulaCheck && actualManifestCheck && sourcePolynomialBindingCheck && normPolynomialCheck

theorem actual_finite_check_parts :
    traceCheck traceW actualRows = true ∧
    recipeCheck actualRows = true ∧
    traceFormulaCheck = true ∧
    actualManifestCheck = true ∧
    sourcePolynomialBindingCheck = true ∧
    normPolynomialCheck = true := by
  exact ⟨actual_trace_check_gate, actual_recipe_check_gate,
    actual_trace_formula_gate, actual_manifest_gate,
    actual_source_binding_gate, actual_norm_polynomial_gate⟩

theorem actual_finite_check : actualFiniteCheck = true := by
  simpa only [actualFiniteCheck, Bool.and_eq_true_eq_eq_true_and_eq_true,
    and_assoc] using actual_finite_check_parts

end DiskCovering.N11.Root.RootDualClosureActual11
