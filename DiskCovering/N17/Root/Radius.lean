module

public import DiskCovering.N17.Root.ExactInput
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! The original 81-variable root and its radius. -/

namespace DiskCovering.N17.Root

noncomputable section

def RootSpec (z : Fin 81 → ℝ) : Prop :=
  (∀ i, |z i - (Root.centerNumerator i : ℝ) / Root.centerDenominator| ≤
    (Root.boxNumerator : ℝ) / Root.boxDenominator) ∧
  ∀ i, Root.equation z i = 0

/-- The choice is only known to identify the intended root once the explicit
existence and uniqueness goal below has been proved. -/
def exactRoot : Fin 81 → ℝ := by
  classical
  exact if h : ∃ z, RootSpec z then Classical.choose h else 0

/-- Radius of the actual candidate.  The squared-radius coordinate is local
to the source system; the final mathematical target is this radius. -/
def radius : ℝ := Real.sqrt (exactRoot 42)

theorem exactRoot_spec (h : ∃ z, RootSpec z) : RootSpec exactRoot := by
  classical
  simpa only [exactRoot, dite_eq_left h] using Classical.choose_spec h

abbrev RootIdentityGoal : Prop := ∃! z, RootSpec z

end
end DiskCovering.N17.Root
