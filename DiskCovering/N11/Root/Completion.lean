module

public import DiskCovering.N11.Root.RootFinish
public import DiskCovering.N11.Root.RootDualClosureActual
public import DiskCovering.N11.Root.RootStress23Actual
public import DiskCovering.N11.Root.RootStress23ActualGate

@[expose] public section

/-!
The actual dual closure, original matrix rows, and complete nineteen-condition
stress gate give the unconditional public rootGoal. The conditional helpers
keep the arithmetic-to-semantics assembly explicit and reusable.
-/

namespace DiskCovering.N11.ProofTasks

noncomputable section

/-- The scalar closure and stress facts at the same actual root. -/
def RootGoal : Prop :=
  candidateParameters.closure = 0 ∧ Nonempty RootFacts11.RootFacts

theorem rootGoal_of_checks (checks : RootStress23Actual11.Checks) : RootGoal := by
  exact RootFinish11.root_task_of_parts
    RootDualClosureActual11.dualClosure_actual
    (RootStress23Actual11.actualSolve_of_checks checks)
    RootStress23Actual11.matrixRows

/-- All conditions refer to the original fixed rational data, graph, and response. -/
theorem rootGoal_of_check
    (h : RootStress23Actual11.checkStress23 RootStress23Actual11.actualCheckIndices = true) :
    RootGoal :=
  rootGoal_of_checks (RootStress23Actual11.checks_of_full_check h)

/-- The original complete nineteen-condition gate closes the fixed root data. -/
theorem rootGoal : RootGoal :=
  rootGoal_of_check RootStress23Actual11.actualCheck_eq_true


end
end DiskCovering.N11.ProofTasks
