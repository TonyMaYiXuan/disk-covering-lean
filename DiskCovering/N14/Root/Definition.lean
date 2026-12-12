module

public import DiskCovering.Basic
public import DiskCovering.N14.Root.Input
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DiskCovering.N14.Root

noncomputable section

/-- Ascending exact rational coefficients, interpreted at a real argument. -/
def evaluate (coefficients : List ℚ) (x : ℝ) : ℝ :=
  coefficients.foldr (fun c rest => (c : ℝ) + x * rest) 0

def IsRadius (r : ℝ) : Prop :=
  (Input.radiusLo : ℝ) < r ∧ r < (Input.radiusHi : ℝ) ∧
    evaluate Input.radiusPolynomial r = 0

/-- Root existence and uniqueness remain an explicit mathematical exit.
The choice below asserts neither; it is fixed by the actual P and root interval,
and is never defined using the covering optimization problem. -/
def RootGoal : Prop := ∃! r : ℝ, IsRadius r

def exactRoot : ℝ := Classical.epsilon IsRadius

theorem exactRoot_spec (root : RootGoal) : IsRadius exactRoot :=
  Classical.epsilon_spec root.exists

theorem eq_exactRoot (root : RootGoal) (r : ℝ) (hr : IsRadius r) : r = exactRoot :=
  root.unique hr (exactRoot_spec root)

end
end DiskCovering.N14.Root

namespace DiskCovering.N14.Root

/-- The sole public small-disk radius, selected from the actual root predicate. -/
noncomputable def radius : ℝ := Root.exactRoot

end DiskCovering.N14.Root
