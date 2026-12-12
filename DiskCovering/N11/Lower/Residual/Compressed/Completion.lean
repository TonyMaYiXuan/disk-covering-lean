module

public import DiskCovering.N11.Lower.Residual.Compressed.FiniteAcceptance
public import DiskCovering.N11.Lower.Residual.Compressed.SemanticCompletion

@[expose] public section

/-!
The fixed residual closure for the retained 51 original slots.  The finite
certificate is stored directly in the Lean data tables; its binding
checker is evaluated against the original `Residual/Data.lean` actual cases.
The only public endpoint is the already-reviewed `ResidualGoal`.
-/
namespace DiskCovering.N11.Lower.Residual.Compressed.ProofTasks

open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11 GraphSlotBindings.ResidualCompressed11
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-evaluated fixed gates for every graph, Gram factor, scalar table,
polynomial coefficient certificate, and the binding to the original slots. -/
theorem residualActualChecks : FixedChecks := by
  exact residualFiniteChecks

theorem actualGraphsGate : checkActualGraphs actual = true :=
  actualGraphGate

theorem actualPolynomialsGate : checkActualPolynomials actual = true :=
  actualPolynomialGate

/-- Every retained original slot is impossible below the unique N=11 radius.
`residualGoal_of_quantitative_lower` discharges the strict comparison using
the existing lower target for this same radius. -/
theorem residualGoal : ResidualGoal :=
  residualGoal_of_fixed_checks residualActualChecks


end
end DiskCovering.N11.Lower.Residual.Compressed.ProofTasks
