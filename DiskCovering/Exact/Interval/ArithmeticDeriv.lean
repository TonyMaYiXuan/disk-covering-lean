module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.Exact.Interval

theorem deriv_inv_form {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hne : f x ≠ 0) :
    HasDerivAt (fun u => (f u)⁻¹) (-(d*(f x)⁻¹*(f x)⁻¹)) x := by
  have he : -d/(f x)^2 = -(d*(f x)⁻¹*(f x)⁻¹) := by
    rw [div_eq_mul_inv, ← inv_pow, pow_two]
    ring
  rw [← he]
  exact hf.inv hne

theorem deriv_sqrt_form {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hne : f x ≠ 0) :
    HasDerivAt (fun u => Real.sqrt (f u)) (d*(2*Real.sqrt (f x))⁻¹) x := by
  simpa only [div_eq_mul_inv] using hf.sqrt hne

end DiskCovering.Exact.Interval
