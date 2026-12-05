module

public import DiskCovering.N21.Root.Definition
meta import DiskCovering.N21.Root.Definition
public import DiskCovering.N21.Root.CertificateRuntime
meta import DiskCovering.N21.Root.CertificateRuntime

@[expose] public section

/-! Actual finite data → pure rational check → Banach soundness → the same
designated root.  This file contains the acceptance theorem, not an
assumption that the external Python verifier returned success. -/

namespace DiskCovering.N21.Root

def actual : Certificate.Data 36 where
  rows := equations
  center := seed
  inverse := inverse
  radius := boxRadius

set_option maxRecDepth 100000 in
theorem actual_cachedCheck : Certificate.cachedCheck actual = true := by native_decide

theorem actual_check : Certificate.check actual = true := by
  rw [← Certificate.cachedCheck_eq_check]
  exact actual_cachedCheck

theorem existsUnique_root : ∃! z : Vector, RootSpec z := by
  exact Certificate.sound actual actual_check

theorem exactRoot_spec : RootSpec exactRoot := by
  exact Classical.epsilon_spec existsUnique_root.exists

theorem exactRoot_unique {z : Vector} (hz : RootSpec z) : z = exactRoot := by
  obtain ⟨x, hx, hu⟩ := existsUnique_root
  exact (hu z hz).trans (hu exactRoot exactRoot_spec).symm

theorem exactRoot_system : system exactRoot = 0 := exactRoot_spec.2

theorem exactRoot_constraint (i : Fin 15) : Expr.eval (constraints i) exactRoot = 0 :=
  system_zero_constraints exactRoot_system i

theorem root_radius_bounds : (radiusLower : ℝ) < radius ∧ radius < (radiusUpper : ℝ) :=
  radius_bounds_of_spec exactRoot_spec

theorem radius_positive : 0 < radius := by
  have hlo : (0 : ℝ) < (radiusLower : ℝ) := by norm_num [radiusLower]
  exact hlo.trans root_radius_bounds.1

theorem radius_lt_one : radius < 1 := by
  have hhi : (radiusUpper : ℝ) < (1 : ℝ) := by norm_num [radiusUpper]
  exact root_radius_bounds.2.trans hhi

end DiskCovering.N21.Root
