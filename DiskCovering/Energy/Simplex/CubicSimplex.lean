module

public import DiskCovering.Energy.Analytic.TrigonometricCubic
public import Mathlib.Tactic

@[expose] public section

/-! The cubic Taylor polynomial equals its degree-three simplex Bernstein
polarization. Ordered triples are used only in the proof; symmetric triples
identify the 165 distinct coefficients when there are nine coordinates. -/

namespace DiskCovering.Energy.Simplex.CubicSimplex
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def average (x : I → ℝ) (f : I → I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, x i * x j * x k * f i j k

def polar (z : I → ℝ) (c₀ c₁ c₂ c₃ : ℝ) (i j k : I) : ℝ :=
  c₀ + c₁/3 * (z i + z j + z k) +
    c₂/3 * (z i*z j + z i*z k + z j*z k) + c₃*z i*z j*z k

theorem average_add (x : I → ℝ) (f g : I → I → I → ℝ) :
    average x (fun i j k => f i j k + g i j k) = average x f + average x g := by
  simp [average, mul_add, Finset.sum_add_distrib]

theorem average_smul (x : I → ℝ) (f : I → I → I → ℝ) (c : ℝ) :
    average x (fun i j k => c * f i j k) = c * average x f := by
  unfold average
  have ht (i j k : I) : x i*x j*x k*(c*f i j k) = c*(x i*x j*x k*f i j k) := by ring
  simp_rw [ht, ← Finset.mul_sum]

theorem average_separated (x f g h : I → ℝ) :
    average x (fun i j k => f i * g j * h k) =
      (∑ i, x i * f i) * (∑ j, x j * g j) * (∑ k, x k * h k) := by
  unfold average
  have ht (i j k : I) : x i*x j*x k*(f i*g j*h k) =
      (x i*f i)*((x j*g j)*(x k*h k)) := by ring
  simp only [ht, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- This is a representation theorem, not an assumed coefficient identity. -/
theorem polar_representation (x z : I → ℝ) (hx : ∑ i, x i = 1)
    (c₀ c₁ c₂ c₃ : ℝ) :
    average x (polar z c₀ c₁ c₂ c₃) =
      c₀ + c₁ * (∑ i, x i*z i) + c₂ * (∑ i, x i*z i)^2 + c₃ * (∑ i, x i*z i)^3 := by
  have hid : polar z c₀ c₁ c₂ c₃ = fun i j k =>
      c₀ * (1*1*1) + c₁/3 * (z i*1*1) + c₁/3 * (1*z j*1) +
      c₁/3 * (1*1*z k) + c₂/3 * (z i*z j*1) + c₂/3 * (z i*1*z k) +
      c₂/3 * (1*z j*z k) + c₃ * (z i*z j*z k) := by
    funext i j k
    unfold polar
    ring
  rw [hid]
  have h0 : average x (fun _ _ _ => 1) = 1 := by
    simpa [hx] using average_separated x (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have hlast : average x (fun _ _ k => z k) = ∑ i, x i*z i := by
    simpa [hx] using average_separated x (fun _ => 1) (fun _ => 1) z
  simp_rw [average_add, average_smul, average_separated]
  simp only [mul_one, hx, h0, hlast]
  ring

theorem average_nonneg (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (f : I → I → I → ℝ) (hf : ∀ i j k, 0 ≤ f i j k) : 0 ≤ average x f := by
  unfold average
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun k _ => mul_nonneg
      (mul_nonneg (mul_nonneg (hx i) (hx j)) (hx k)) (hf i j k))))

theorem average_mono (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (f g : I → I → I → ℝ) (hfg : ∀ i j k, f i j k ≤ g i j k) :
    average x f ≤ average x g := by
  unfold average
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hfg i j k)
      (mul_nonneg (mul_nonneg (hx i) (hx j)) (hx k)))))

/-- Exact centre coefficients specialize the general polarization to the
cubic cosine Taylor polynomial. Rational roundings are compared to these
coefficients using `average_mono`. -/
theorem cosine_representation (x z : I → ℝ) (hx : ∑ i, x i = 1) (a c : ℝ) :
    average x (polar z (a*Real.cos c) (-a*Real.sin c)
      (-a*Real.cos c/2) (a*Real.sin c/6)) =
      a * Analytic.TrigonometricCubic.cosine c (∑ i, x i*z i) := by
  rw [polar_representation x z hx]
  unfold Analytic.TrigonometricCubic.cosine
  ring

end
end DiskCovering.Energy.Simplex.CubicSimplex
