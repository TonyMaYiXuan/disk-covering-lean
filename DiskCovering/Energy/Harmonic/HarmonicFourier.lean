module

public import DiskCovering.Energy.Analytic.CosinePolynomial
public import DiskCovering.Energy.Harmonic.HarmonicFlow

@[expose] public section

/-! Exact Fourier identities for a shared harmonic-response row.
All coefficients below are defined by finite tensor sums. The representation
of the real geometric function is proved, rather than supplied as a premise. -/

namespace DiskCovering.Energy.Harmonic.HarmonicFourier
open DiskCovering.Energy.Graph (weightedEnergy)
open Geometry.Basic (sqNorm vsub)
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def point (D θ : I → ℝ) : Point :=
  (∑ i, D i * Real.cos (θ i), ∑ i, D i * Real.sin (θ i))

def quadratic (D θ : I → ℝ) : ℝ :=
  ∑ i, ∑ j, D i * D j * Real.cos (θ i - θ j)

def quartic (D θ : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    D i * D j * D k * D l * Real.cos ((θ i - θ j) + (θ k - θ l))

theorem point_sqNorm (D θ : I → ℝ) : sqNorm (point D θ) = quadratic D θ := by
  dsimp [sqNorm, point, quadratic]
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.cos_sub]
  ring

theorem quadratic_sq (D θ : I → ℝ) : (quadratic D θ)^2 = quartic D θ := by
  have hswap (i j : I) :
      (∑ k, ∑ l, D i * D j * D k * D l * Real.cos ((θ i - θ j) - (θ k - θ l))) =
      ∑ k, ∑ l, D i * D j * D k * D l * Real.cos ((θ i - θ j) + (θ k - θ l)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [show (θ i - θ j) - (θ l - θ k) = (θ i - θ j) + (θ k - θ l) by ring]
    ring
  have hprod (x y : ℝ) : 2 * Real.cos x * Real.cos y =
      Real.cos (x + y) + Real.cos (x - y) := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  have ht (i j k l : I) :
      D i * D j * Real.cos (θ i - θ j) *
        (D k * D l * Real.cos (θ k - θ l)) =
      (D i * D j * D k * D l * Real.cos ((θ i - θ j) + (θ k - θ l)) +
      D i * D j * D k * D l * Real.cos ((θ i - θ j) - (θ k - θ l))) / 2 := by
    have h := congrArg (fun z : ℝ => D i * D j * D k * D l * z)
      (hprod (θ i - θ j) (θ k - θ l))
    nlinarith only [h]
  have hid : (quadratic D θ)^2 = quartic D θ := by
    unfold quadratic quartic
    have hsq : ((∑ i, ∑ j, D i * D j * Real.cos (θ i - θ j)) : ℝ)^2 =
        ∑ i, ∑ j, ∑ k, ∑ l, D i * D j * Real.cos (θ i - θ j) *
          (D k * D l * Real.cos (θ k - θ l)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hsq]
    simp_rw [ht, ← Finset.sum_div, Finset.sum_add_distrib, hswap]
    ring
  linarith

theorem point_fourth (D θ : I → ℝ) : (sqNorm (point D θ))^2 = quartic D θ := by
  rw [point_sqNorm, quadratic_sq]

variable {E V : Type*} [Fintype E]

def difference (edges : E → V × V) (T : V → I → ℝ) (e : E) (i : I) : ℝ :=
  T (edges e).1 i - T (edges e).2 i

def realization (T : V → I → ℝ) (θ : I → ℝ) (v : V) : Point := point (T v) θ

omit [Fintype E] in
theorem realization_difference (edges : E → V × V) (T : V → I → ℝ) (θ : I → ℝ) (e : E) :
    vsub (realization T θ (edges e).1) (realization T θ (edges e).2) =
      point (difference edges T e) θ := by
  apply Prod.ext <;> simp [vsub, realization, point, difference,
    sub_mul, Finset.sum_sub_distrib]

omit [Fintype E] in
theorem rod_quadratic (edges : E → V × V) (T : V → I → ℝ) (θ : I → ℝ) (e : E) :
    sqDist (realization T θ (edges e).1) (realization T θ (edges e).2) =
      quadratic (difference edges T e) θ := by
  change sqNorm (vsub _ _) = _
  rw [realization_difference, point_sqNorm]

/-- The exact geometric target-variance function has the asserted quadratic
and quartic Fourier expansion, including its constant term. -/
theorem targetVariance_expansion (edges : E → V × V) (w : E → ℝ)
    (T : V → I → ℝ) (θ : I → ℝ) (r c : ℝ)
    (hr : r ≠ 0) (hsum : ∑ e, w e = 1) :
    targetVarianceGap edges w (realization T θ) r c =
      (1 - 2*c) * (∑ e, w e * quadratic (difference edges T e) θ) +
      c / r^2 * (∑ e, w e * quartic (difference edges T e) θ) + (c-1)*r^2 := by
  have ht (e : E) :
      w e * (quadratic (difference edges T e) θ - r^2)^2 =
      w e * quartic (difference edges T e) θ -
      2 * r^2 * (w e * quadratic (difference edges T e) θ) + w e * r^4 := by
    rw [← quadratic_sq]
    ring
  unfold targetVarianceGap weightedEnergy
  simp_rw [rod_quadratic, ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  field_simp [hr]
  ring

end
end DiskCovering.Energy.Harmonic.HarmonicFourier
