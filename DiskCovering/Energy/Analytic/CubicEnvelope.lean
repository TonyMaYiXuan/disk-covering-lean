module

public import DiskCovering.Energy.Simplex.CubicSimplex

@[expose] public section

/-! Taylor and coefficient-rounding errors for a whole simplex.
The polynomial identity is supplied by CubicSimplex, so the hypotheses here
are only the individual coefficient and vertex bounds. -/

namespace DiskCovering.Energy.Analytic.CubicSimplex
open Simplex.CubicSimplex (average average_add average_mono average_separated cosine_representation polar)
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

theorem average_const (x : I → ℝ) (hx : ∑ i, x i = 1) (c : ℝ) :
    average x (fun _ _ _ => c) = c := by
  have h := average_separated x (fun _ => c) (fun _ => 1) (fun _ => 1)
  simpa [← Finset.sum_mul, hx] using h

theorem phase_abs_le (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (R : ℝ) (hz : ∀ i, |z i| ≤ R) : |∑ i, x i*z i| ≤ R := by
  calc
    _ ≤ ∑ i, |x i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, x i * |z i| := by simp_rw [abs_mul, abs_of_nonneg (hx _)]
    _ ≤ ∑ i, x i * R := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hz i) (hx i))
    _ = R := by rw [← Finset.sum_mul, hsum, one_mul]

theorem average_error (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    (f g : I → I → I → ℝ) (δ : ℝ)
    (hδ : ∀ i j k, |f i j k - g i j k| ≤ δ) :
    |average x f - average x g| ≤ δ := by
  have hl := average_mono x hx (fun i j k => g i j k - δ) f
    (fun i j k => by have h := (abs_le.mp (hδ i j k)).1; linarith)
  have hu := average_mono x hx f (fun i j k => g i j k + δ)
    (fun i j k => by have h := (abs_le.mp (hδ i j k)).2; linarith)
  have hminus : average x (fun i j k => g i j k - δ) = average x g - δ := by
    simpa only [sub_eq_add_neg, average_const x hsum] using
      average_add x g (fun _ _ _ => -δ)
  have hplus := average_add x g (fun _ _ _ => δ)
  rw [average_const x hsum] at hplus
  rw [hminus] at hl
  rw [hplus] at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Remainder and rounding errors add *after* proving that the cubic table
represents the Taylor polynomial on the entire simplex. -/
theorem cosine_envelope_error (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (a c R δ : ℝ)
    (hz : ∀ i, |z i| ≤ R) (rounded : I → I → I → ℝ)
    (hround : ∀ i j k, |rounded i j k -
      polar z (a*Real.cos c) (-a*Real.sin c) (-a*Real.cos c/2) (a*Real.sin c/6) i j k| ≤ δ) :
    |a * Real.cos (c + ∑ i, x i*z i) - average x rounded| ≤ |a| * R^4/24 + δ := by
  have ht := DiskCovering.Energy.Analytic.TrigonometricCubic.weighted_cosine_error a c (∑ i, x i*z i) R
    (phase_abs_le x z hx hsum R hz)
  have hr := average_error x hx hsum rounded
    (polar z (a*Real.cos c) (-a*Real.sin c) (-a*Real.cos c/2) (a*Real.sin c/6)) δ hround
  rw [cosine_representation x z hsum a c] at hr
  have hr' : |a * DiskCovering.Energy.Analytic.TrigonometricCubic.cosine c (∑ i, x i*z i) - average x rounded| ≤ δ := by
    rwa [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add ht hr')

theorem cosine_upper (x z : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (a c R δ U : ℝ)
    (hz : ∀ i, |z i| ≤ R) (rounded : I → I → I → ℝ)
    (hround : ∀ i j k, |rounded i j k -
      polar z (a*Real.cos c) (-a*Real.sin c) (-a*Real.cos c/2) (a*Real.sin c/6) i j k| ≤ δ)
    (hupper : ∀ i j k, rounded i j k + |a| * R^4/24 + δ ≤ U) :
    a * Real.cos (c + ∑ i, x i*z i) ≤ U := by
  have he := (abs_le.mp (cosine_envelope_error x z hx hsum a c R δ hz rounded hround)).2
  have hu := average_mono x hx rounded (fun _ _ _ => U - (|a| * R^4/24 + δ))
    (fun i j k => by linarith [hupper i j k])
  rw [average_const x hsum] at hu
  linarith

end
end DiskCovering.Energy.Analytic.CubicSimplex
