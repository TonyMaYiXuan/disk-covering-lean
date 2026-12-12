module

public import DiskCovering.Energy.Analytic.CosineGrouping

@[expose] public section

/-! Signed-frequency grouping with real coefficients. -/

namespace DiskCovering.Energy.Analytic.CosinePolynomial
open scoped BigOperators
noncomputable section
variable {I M T : Type*} [Fintype I] [Fintype M] [Fintype T] [DecidableEq M]

/-- Group finite real coefficients, preserving the represented function.
Opposite frequencies agree because cosine is even. -/
theorem evaluate_grouped_real
    (a : M → I → ℤ) (raw : T → I → ℤ) (index : T → M)
    (c : M → ℝ) (d : T → ℝ)
    (hcoeff : ∀ m, c m = ∑ t, if index t = m then d t else 0)
    (hfreq : ∀ t, raw t = a (index t) ∨ raw t = -a (index t))
    (θ : I → ℝ) :
    evaluate (fun m i => (a m i : ℝ)) c θ =
      ∑ t, d t * Real.cos (phase (fun i => (raw t i : ℝ)) θ) := by
  unfold evaluate
  simp_rw [hcoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hcos : Real.cos (phase (fun i => (raw t i : ℝ)) θ) =
      Real.cos (phase (fun i => (a (index t) i : ℝ)) θ) := by
    rcases hfreq t with hp | hn
    · rw [hp]
    · simp [hn, phase, Finset.sum_neg_distrib]
  rw [hcos]
  simp [ite_mul]

/-- Grouping also preserves the actual directional second derivative.
This applies to exact real algebraic coefficients as well as rationals. -/
theorem second_grouped_real
    (a : M → I → ℤ) (raw : T → I → ℤ) (index : T → M)
    (c : M → ℝ) (d : T → ℝ)
    (hcoeff : ∀ m, c m = ∑ t, if index t = m then d t else 0)
    (hfreq : ∀ t, raw t = a (index t) ∨ raw t = -a (index t))
    (θ h : I → ℝ) :
    second (fun m i => (a m i : ℝ)) c θ h =
      second (fun t i => (raw t i : ℝ)) d θ h := by
  let kernel : (I → ℤ) → ℝ := fun f =>
    Real.cos (phase (fun i => (f i : ℝ)) θ) *
      (phase (fun i => (f i : ℝ)) h)^2
  have hk (t : T) : kernel (raw t) = kernel (a (index t)) := by
    rcases hfreq t with hp | hn
    · rw [hp]
    · rw [hn]
      exact second_kernel_neg (a (index t)) θ h
  have heq : second (fun t i => (raw t i : ℝ)) d θ h =
      -(∑ t, d t * kernel (raw t)) := by
    simp [second, kernel, Finset.sum_neg_distrib, mul_assoc]
  have heqM : second (fun m i => (a m i : ℝ)) c θ h =
      -(∑ m, c m * kernel (a m)) := by
    simp [second, kernel, Finset.sum_neg_distrib, mul_assoc]
  rw [heqM, heq]
  congr 1
  simp_rw [hcoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [hk]
  simp [ite_mul]

end
end DiskCovering.Energy.Analytic.CosinePolynomial
