module

public import DiskCovering.N20.Root.CheckerCore
public import DiskCovering.Exact.Root.BoxContraction
public import DiskCovering.Exact.Matrix.HarmonicResponse

@[expose] public section

/-! Soundness of the pure rational preconditioned-root certificate. -/
namespace DiskCovering.N20.Root.Checker

open scoped BigOperators Matrix
open Quadratic

theorem inverse_injective {n : ℕ} (Y J : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, (∑ j, |(1-Y*J) i j|) ≤ (1/2 : ℝ)) :
    Function.Injective Y.mulVec := by
  have hn : Exact.Matrix.HarmonicResponse.rowNorm (1-Y*J) ≤ (1/2 : ℝ) :=
    Exact.Matrix.HarmonicResponse.rowNorm_le _ (by norm_num) hrow
  have hp : IsUnit (Y*J) :=
    Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual (Y*J) 1 (by simpa using hn) (by norm_num)
  have hdet : (Y*J).det ≠ 0 := ((Y*J).isUnit_iff_isUnit_det.mp hp).ne_zero
  have hYdet : Y.det ≠ 0 := by
    intro h
    apply hdet
    rw [Matrix.det_mul, h, zero_mul]
  have hY : IsUnit Y := Y.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hYdet)
  exact Matrix.mulVec_injective_iff_isUnit.mpr hY

/-- Soundness contains the entire real existence claim.  No numerical root or
existence theorem occurs among the certificate fields. -/
theorem check_sound {n : ℕ} (c : Certificate n) (hc : check c = true) :
    ∃ x : Fin n → ℝ, x ∈ Exact.Root.BoxContraction.box (center c) (c.radius : ℝ) ∧
      evaluate c.polynomials x = 0 ∧
      ∀ y ∈ Exact.Root.BoxContraction.box (center c) (c.radius : ℝ),
        evaluate c.polynomials y = 0 → y = x := by
  have hcheck : 0 < c.radius ∧ ∀ i,
      |(diagnostics c).correction i| ≤ c.radius / 2 ∧
      (diagnostics c).budget i ≤ 1/2 := by
    simpa only [check, decide_eq_true_eq] using hc
  have hρ : (0 : ℝ) < c.radius := by exact_mod_cast hcheck.1
  have hcenter : ∀ i,
      |(preconditioner c *ᵥ evaluate c.polynomials (center c)) i| ≤ (c.radius : ℝ)/2 := by
    intro i
    rw [← diagnostics_correction]
    exact_mod_cast (hcheck.2 i).1
  have hbudget : ∀ i,
      (∑ j, |(1-preconditioner c * jacobian c.polynomials (center c)) i j|) +
        (c.radius : ℝ) * (∑ j, |preconditioner c i j| * ((c.polynomials j).curvature : ℝ))
          ≤ (1/2 : ℝ) := by
    intro i
    rw [← diagnostics_budget]
    have hcast : (((diagnostics c).budget i : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hcheck.2 i).2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hrow : ∀ i,
      (∑ j, |(1-preconditioner c * jacobian c.polynomials (center c)) i j|) ≤ (1/2 : ℝ) := by
    intro i
    have hnonneg : 0 ≤ (c.radius : ℝ) *
        (∑ j, |preconditioner c i j| * ((c.polynomials j).curvature : ℝ)) := by
      apply mul_nonneg hρ.le
      exact Finset.sum_nonneg (fun j _ =>
        mul_nonneg (abs_nonneg _) ((c.polynomials j).curvature_nonneg))
    linarith [hbudget i]
  exact Exact.Root.BoxContraction.exists_zero_and_unique (evaluate c.polynomials) (preconditioner c)
    (center c) c.radius (c.radius/2) (1/2)
    hρ.le (by positivity) (by norm_num) (by norm_num) (by linarith)
    (inverse_injective _ _ hrow) hcenter
    (fun x hx y hy i => newton_coordinate_lipschitz c.polynomials
      (preconditioner c) (center c) x y c.radius (1/2) hρ.le hx hy hbudget i)

end DiskCovering.N20.Root.Checker
