module

public import DiskCovering.N11.Root.RootQuadraticTraceFiniteBase
public import DiskCovering.N11.Root.RootQuadraticTraceGateTrace
public import DiskCovering.N11.Root.RootQuadraticTraceGateRecipe
public import DiskCovering.N11.Root.RootQuadraticTraceGateFormula
public import DiskCovering.N11.Root.RootQuadraticTraceGateManifest
public import DiskCovering.N11.Root.RootQuadraticTraceGateSourceBinding
public import DiskCovering.N11.Root.RootQuadraticTraceGateNormIdentity

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.RootDualClosureActual11

open DiskCovering.N11.RootQuadraticTrace11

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


end DiskCovering.N11.RootDualClosureActual11
