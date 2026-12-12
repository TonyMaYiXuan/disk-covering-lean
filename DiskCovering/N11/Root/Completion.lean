module

public import DiskCovering.N11.Root.Finish
public import DiskCovering.N11.Root.DualClosureActual
public import DiskCovering.N11.Root.Stress23Actual
public import DiskCovering.N11.Root.Stress23Checks
meta import DiskCovering.N11.Root.Stress23Checks
meta import DiskCovering.N11.Root.DualClosureActual
meta import DiskCovering.N11.Root.Stress23Actual

@[expose] public section

/-!
The actual dual closure, original matrix rows, and complete nineteen-condition
stress gate give the unconditional public rootGoal. The conditional helpers
keep the arithmetic-to-semantics assembly explicit and reusable.
-/

namespace DiskCovering.N11.Root.RootStress23Actual11

theorem actualCheck_eq_true :
    checkStress23 actualCheckIndices = true := by
  native_decide

end DiskCovering.N11.Root.RootStress23Actual11

namespace DiskCovering.N11.Root.ProofTasks

noncomputable section

/-- The scalar closure and stress facts at the same actual root. -/
def RootGoal : Prop :=
  candidateParameters.closure = 0 ∧ Nonempty DiskCovering.N11.Root.RootFacts11.RootFacts

theorem rootGoal_of_checks (checks : DiskCovering.N11.Root.RootStress23Actual11.Checks) : RootGoal := by
  exact DiskCovering.N11.Root.RootFinish11.root_task_of_parts
    DiskCovering.N11.Root.RootDualClosureActual11.dualClosure_actual
    (DiskCovering.N11.Root.RootStress23Actual11.actualSolve_of_checks checks)
    DiskCovering.N11.Root.RootStress23Actual11.matrixRows

/-- All conditions refer to the original fixed rational data, graph, and response. -/
theorem rootGoal_of_check
    (h : DiskCovering.N11.Root.RootStress23Actual11.checkStress23 DiskCovering.N11.Root.RootStress23Actual11.actualCheckIndices = true) :
    RootGoal :=
  rootGoal_of_checks (DiskCovering.N11.Root.RootStress23Actual11.checks_of_full_check h)

/-- The original complete nineteen-condition gate closes the fixed root data. -/
theorem rootGoal : RootGoal :=
  rootGoal_of_check DiskCovering.N11.Root.RootStress23Actual11.actualCheck_eq_true


end
end DiskCovering.N11.Root.ProofTasks
