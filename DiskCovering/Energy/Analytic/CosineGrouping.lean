module

public import DiskCovering.Energy.Analytic.CosinePolynomial

@[expose] public section

/-! A signed-frequency grouping lemma for the actual second derivative. -/

namespace DiskCovering.Energy.Analytic.CosinePolynomial

open scoped BigOperators
noncomputable section

variable {I M T : Type*} [Fintype I] [Fintype M] [Fintype T] [DecidableEq M]

/-- Squaring the directional phase makes the second-derivative kernel
invariant under replacing an integer frequency by its negative. -/
theorem second_kernel_neg (a : I → ℤ) (θ h : I → ℝ) :
    Real.cos (phase (fun i => ((-a) i : ℝ)) θ) *
        (phase (fun i => ((-a) i : ℝ)) h)^2 =
      Real.cos (phase (fun i => (a i : ℝ)) θ) *
        (phase (fun i => (a i : ℝ)) h)^2 := by
  simp [phase, Finset.sum_neg_distrib]

/-- A pointwise finite coefficient sum and a signed frequency identity
prove grouping of the actual second derivative. There is no hypothesis
about a preexisting continuous Hessian or a Bernstein representation. -/
theorem second_grouped
    (a : M → I → ℤ) (raw : T → I → ℤ) (index : T → M)
    (c : M → ℚ) (d : T → ℚ)
    (hcoeff : ∀ m, c m = ∑ t, if index t = m then d t else 0)
    (hfreq : ∀ t, raw t = a (index t) ∨ raw t = -a (index t))
    (θ h : I → ℝ) :
    second (fun m i => (a m i : ℝ)) (fun m => (c m : ℝ)) θ h =
      second (fun t i => (raw t i : ℝ)) (fun t => (d t : ℝ)) θ h := by
  let kernel : (I → ℤ) → ℝ := fun f =>
    Real.cos (phase (fun i => (f i : ℝ)) θ) *
      (phase (fun i => (f i : ℝ)) h)^2
  have hk (t : T) : kernel (raw t) = kernel (a (index t)) := by
    rcases hfreq t with hp | hn
    · rw [hp]
    · rw [hn]
      exact second_kernel_neg (a (index t)) θ h
  have heq (freq : T → I → ℤ) (coeff : T → ℚ) :
      second (fun t i => (freq t i : ℝ)) (fun t => (coeff t : ℝ)) θ h =
        -(∑ t, (coeff t : ℝ) * kernel (freq t)) := by
    simp [second, kernel, Finset.sum_neg_distrib, mul_assoc]
  have heqM : second (fun m i => (a m i : ℝ)) (fun m => (c m : ℝ)) θ h =
      -(∑ m, (c m : ℝ) * kernel (a m)) := by
    simp [second, kernel, Finset.sum_neg_distrib, mul_assoc]
  rw [heqM, heq]
  congr 1
  simp_rw [hcoeff, Rat.cast_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [hk]
  simp [apply_ite, ite_mul]


end
end DiskCovering.Energy.Analytic.CosinePolynomial
