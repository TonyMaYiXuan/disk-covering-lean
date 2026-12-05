module

public import DiskCovering.N14.Root.Isolation
public import DiskCovering.N14.Configuration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The chart variable is a Mobius adapter of the sole public radius. -/
namespace DiskCovering.N14.Root

/-- Exact identity for the two original seventeen-degree polynomials. -/
theorem mobius_identity (r : ℝ) (h : 1 + r ≠ 0) :
    (1 + r)^17 * evaluate Input.chartPolynomial ((1-r)/(1+r)) =
      512 * evaluate Input.radiusPolynomial r := by
  norm_num [evaluate, Input.chartPolynomial, Input.radiusPolynomial]
  field_simp [h]
  ring

theorem chartVariable_pos : 0 < chartVariable := by
  have hr := radius_pos
  have hu := radius_lt_one_third
  exact div_pos (by linarith) (by linarith)

theorem chartVariable_lt_one : chartVariable < 1 := by
  have hr := radius_pos
  have hd : 0 < 1 + radius := by linarith
  change (1-radius)/(1+radius) < 1
  apply (div_lt_iff₀ hd).mpr
  linarith

theorem chartPolynomial_zero : evaluate Input.chartPolynomial chartVariable = 0 := by
  have hr := radius_pos
  have hd : 1 + radius ≠ 0 := by linarith
  have h := mobius_identity radius hd
  rw [radius_isRadius.2.2, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 17 hd)

theorem chartVariable_sqrt_sq : (Real.sqrt chartVariable)^2 = chartVariable :=
  Real.sq_sqrt chartVariable_pos.le

theorem chartVariable_sqrt_pos : 0 < Real.sqrt chartVariable :=
  Real.sqrt_pos.2 chartVariable_pos

end DiskCovering.N14.Root
