module

public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Energy.Harmonic.HarmonicTensorBounds

@[expose] public section

namespace DiskCovering.Energy.Analytic.CosineComparison
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial
noncomputable section
variable {I M N : Type*} [Fintype I] [Fintype M] [Fintype N]

theorem first_eq_of_evaluate_eq (a : M → I → ℝ) (c : M → ℝ)
    (b : N → I → ℝ) (d : N → ℝ)
    (heq : ∀ θ, evaluate a c θ=evaluate b d θ) (θ h : I → ℝ) :
    first a c θ h=first b d θ h := by
  have hf : (fun t : ℝ => evaluate a c (line θ h t)) =
      (fun t : ℝ => evaluate b d (line θ h t)) := funext fun t => heq _
  have h1 := evaluate_line_deriv a c θ h 0
  have h2 := evaluate_line_deriv b d θ h 0
  rw [hf] at h1
  simpa only [line_zero] using h1.unique h2

theorem second_eq_of_evaluate_eq (a : M → I → ℝ) (c : M → ℝ)
    (b : N → I → ℝ) (d : N → ℝ)
    (heq : ∀ θ, evaluate a c θ=evaluate b d θ) (θ h : I → ℝ) :
    second a c θ h=second b d θ h := by
  have hf : (fun t : ℝ => first a c (line θ h t) h) =
      (fun t : ℝ => first b d (line θ h t) h) :=
    funext fun t => first_eq_of_evaluate_eq a c b d heq _ h
  have h1 := first_line_deriv a c θ h 0
  have h2 := first_line_deriv b d θ h 0
  rw [hf] at h1
  simpa only [line_zero] using h1.unique h2

theorem phase_sq_le (a h : I → ℝ) (B : ℝ) (hB : ∑ i, (a i)^2 ≤ B) :
    (phase a h)^2 ≤ B*(∑ i, (h i)^2) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) a h
  exact hc.trans (mul_le_mul_of_nonneg_right hB (Finset.sum_nonneg fun i _ => sq_nonneg _))

theorem second_error (a : M → I → ℝ) (c d : M → ℝ) (θ h : I → ℝ)
    (B : ℝ) (hB : ∀ m, ∑ i, (a m i)^2 ≤ B) :
    |second a c θ h-second a d θ h| ≤
      Harmonic.HarmonicTensorBounds.mass (c-d)*(B*(∑ i, (h i)^2)) := by
  have hid : second a c θ h-second a d θ h =
      ∑ m, (c m-d m)*(-Real.cos (phase (a m) θ)*(phase (a m) h)^2) := by
    unfold second
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hid]
  apply Harmonic.HarmonicTensorBounds.pairing_bound
  intro m
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (phase (a m) h))]
  calc
    _ ≤ (phase (a m) h)^2 := mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
    _ ≤ _ := phase_sq_le (a m) h B (hB m)

end
end DiskCovering.Energy.Analytic.CosineComparison
