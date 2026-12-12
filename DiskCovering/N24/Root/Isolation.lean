module

public import DiskCovering.N24.Root.RationalChecks

@[expose] public section

namespace DiskCovering.N24.Root
noncomputable section

def IsRoot (z : Vector) : Prop :=
  z ∈ Metric.closedBall (fun i : Fin 42 => (seed i : ℝ)) (boxRadius : ℝ) ∧ system z = 0

theorem actual_check : Exact.Root.PolynomialExprCertificate.check actual = true :=
  decide_eq_true (conditions_of_rows all_rows)

/-- Banach on the frozen 42-coordinate box, for all contact and stationarity equations. -/
theorem exists_unique : ∃! z : Vector, IsRoot z := Exact.Root.PolynomialExprCertificate.sound actual actual_check

theorem root_exists_unique : ∃! z : Vector, IsRoot z := exists_unique

def exactRoot : Vector := Classical.choose exists_unique

theorem exactRoot_isRoot : IsRoot exactRoot := (Classical.choose_spec exists_unique).1

theorem eq_exactRoot {z : Vector} (hz : IsRoot z) : z = exactRoot :=
  (Classical.choose_spec exists_unique).2 z hz

theorem exactRoot_constraint (k : Fin 18) : Expr.eval (constraints k) exactRoot = 0 :=
  constraint_zero exactRoot_isRoot.2 k

theorem stationary_exactRoot (j : Fin 24) : Expr.eval (stationarity j) exactRoot = 0 :=
  stationarity_zero exactRoot_isRoot.2 j

theorem coordinate_bounds (i : Fin 42) : (seed i : ℝ) - boxRadius ≤ exactRoot i ∧
    exactRoot i ≤ (seed i : ℝ) + boxRadius := by
  let c : Vector := fun j => (seed j : ℝ)
  have hb : ‖exactRoot - c‖ ≤ (boxRadius : ℝ) := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using exactRoot_isRoot.1
  have h := (norm_le_pi_norm (exactRoot-c) i).trans hb
  change |exactRoot i - (seed i : ℝ)| ≤ _ at h
  rcases abs_le.mp h with ⟨hl,hu⟩
  constructor <;> linarith

end
end DiskCovering.N24.Root
