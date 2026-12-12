module

public import DiskCovering.Energy.Analytic.CosinePolynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! A one-variable second-derivative lower bound for a finite cosine sum.
The lower bound may be negative; no PSD assumption is placed on a correction
matrix, and the statement covers both endpoints of the closed segment. -/
namespace DiskCovering.N14.Lower.Energy.CosineQuadraticLower
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial Set
noncomputable section

theorem line_lower {I M : Type*} [Fintype I] [Fintype M]
    (a : M → I → ℝ) (c : M → ℝ) (theta direction : I → ℝ) (kappa : ℝ)
    (hsecond : ∀ t ∈ Icc (0 : ℝ) 1,
      kappa ≤ second a c (line theta direction t) direction) :
    evaluate a c theta + first a c theta direction + kappa/2 ≤
      evaluate a c (line theta direction 1) := by
  let f : ℝ → ℝ := fun t => evaluate a c (line theta direction t)
  let f' : ℝ → ℝ := fun t => first a c (line theta direction t) direction
  let f'' : ℝ → ℝ := fun t => second a c (line theta direction t) direction
  let g : ℝ → ℝ := fun t => f t-(kappa/2)*t^2
  let g' : ℝ → ℝ := fun t => f' t-kappa*t
  let g'' : ℝ → ℝ := fun t => f'' t-kappa
  have hdf t : HasDerivAt f (f' t) t := evaluate_line_deriv a c theta direction t
  have hddf t : HasDerivAt f' (f'' t) t := first_line_deriv a c theta direction t
  have hdg t : HasDerivAt g (g' t) t := by
    convert! (hdf t).sub (((hasDerivAt_id t).pow 2).const_mul (kappa/2)) using 1;
      dsimp [g, g']; ring
  have hddg t : HasDerivAt g' (g'' t) t := by
    convert! (hddf t).sub ((hasDerivAt_id t).const_mul kappa) using 1;
      dsimp [g', g'']; ring
  have hcont : ContinuousOn g (Icc 0 1) :=
    (show Differentiable ℝ g from fun t => (hdg t).differentiableAt).continuous.continuousOn
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont
      (fun t _ => (hdg t).hasDerivWithinAt)
      (fun t _ => (hddg t).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hsecond t (interior_subset ht)))
  have hs := hconv.le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (by norm_num : (0 : ℝ) < 1) (hdg 0)
  simp only [g', g, f', f, line_zero, slope_def_field, sub_zero, div_one,
    one_pow, mul_zero, mul_one] at hs
  linarith

theorem constant_mode_lower {I M : Type*} [Fintype I] [Fintype M]
    (a : M → I → ℝ) (c lower : M → ℝ) (theta direction : I → ℝ)
    (hmode : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k,
      lower k ≤ -c k*Real.cos (phase (a k) (line theta direction t))) :
    evaluate a c theta + first a c theta direction +
      (∑ k, lower k*(phase (a k) direction)^2)/2 ≤
        evaluate a c (line theta direction 1) := by
  apply line_lower
  intro t ht
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (hmode t ht k) (sq_nonneg _)

end
end DiskCovering.N14.Lower.Energy.CosineQuadraticLower
