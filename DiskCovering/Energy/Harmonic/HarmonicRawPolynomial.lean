module

public import DiskCovering.Energy.Harmonic.HarmonicFourierCoefficients
public import DiskCovering.Energy.Harmonic.HarmonicCoefficientBounds

@[expose] public section

/-! The finite tensors before Fourier grouping represent the geometric
function and control its actual directional second derivative everywhere. -/

namespace DiskCovering.Energy.Harmonic.HarmonicFourier
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicTensorBounds
noncomputable section

abbrev RawMode (n : ℕ) := (Fin n × Fin n) ⊕ ((Fin n × Fin n) × (Fin n × Fin n))

def rawFrequency {n : ℕ} : RawMode n → Frequency n := Sum.elim
  (fun p => pairFrequency p.1 p.2)
  (fun p => fourthFrequency p.1.1 p.1.2 p.2.1 p.2.2)

def rawFrequencyReal {n : ℕ} (m : RawMode n) (i : Fin n) : ℝ := rawFrequency m i

theorem raw_phase_pair {n : ℕ} (p : Fin n × Fin n) (θ : Fin n → ℝ) :
    Analytic.CosinePolynomial.phase (rawFrequencyReal (Sum.inl p)) θ = θ p.1-θ p.2 :=
  pair_phase p.1 p.2 θ

theorem raw_phase_fourth {n : ℕ} (p : (Fin n × Fin n) × (Fin n × Fin n)) (θ : Fin n → ℝ) :
    Analytic.CosinePolynomial.phase (rawFrequencyReal (Sum.inr p)) θ =
      (θ p.1.1-θ p.1.2)+(θ p.2.1-θ p.2.2) :=
  fourth_phase p.1.1 p.1.2 p.2.1 p.2.2 θ

theorem weighted_pairing {E J : Type*} [Fintype E] [Fintype J]
    (w : E → ℝ) (f : E → J → ℝ) (b : J → ℝ) :
    (∑ j, weighted w f j * b j) = ∑ e, w e * ∑ j, f e j * b j := by
  simp only [weighted, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.mul_sum, mul_assoc]

theorem raw_evaluate {n : ℕ} {E : Type*} [Fintype E]
    (w : E → ℝ) (D : E → Fin n → ℝ) (target : ℝ) (θ : Fin n → ℝ) :
    Analytic.CosinePolynomial.evaluate rawFrequencyReal (strengthenedCoefficients w D target) θ =
      (5/8 : ℝ) * (∑ e, w e * quadratic (D e) θ) +
        ((3/16 : ℝ)/target) * (∑ e, w e * quartic (D e) θ) := by
  unfold Analytic.CosinePolynomial.evaluate
  rw [Fintype.sum_sum_type]
  simp only [strengthenedCoefficients, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul, raw_phase_pair, raw_phase_fourth, mul_assoc, ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [quadraticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp [DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic, tensor, quadratic, Fintype.sum_prod_type]
  · congr 1
    rw [quarticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp only [DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic, DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic, tensor,
      Fintype.sum_prod_type, quartic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem raw_targetVariance {n : ℕ} {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (T : V → Fin n → ℝ)
    (θ : Fin n → ℝ) (r : ℝ) (hr : r ≠ 0) (hsum : ∑ e, w e = 1) :
    targetVarianceGap edges w (realization T θ) r (3/16) =
      Analytic.CosinePolynomial.evaluate rawFrequencyReal
        (strengthenedCoefficients w (difference edges T) (r^2)) θ + ((3/16 : ℝ)-1)*r^2 := by
  rw [targetVariance_expansion edges w T θ r (3/16) hr hsum, raw_evaluate]
  norm_num

theorem raw_phase_sq_le {n : ℕ} (m : RawMode n) (h : Fin n → ℝ) :
    (Analytic.CosinePolynomial.phase (rawFrequencyReal m) h)^2 ≤ 16 * ∑ i, h i^2 := by
  have hs (i : Fin n) : h i^2 ≤ ∑ j, h j^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (h j)) (Finset.mem_univ i)
  have h0 : 0 ≤ ∑ j, h j^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp (i j : Fin n) : (h i-h j)^2 ≤ 4 * ∑ k, h k^2 := by
    nlinarith [hs i, hs j, sq_nonneg (h i+h j)]
  rcases m with p | p
  · rw [raw_phase_pair]
    nlinarith [hp p.1 p.2]
  · rw [raw_phase_fourth]
    nlinarith [hp p.1.1 p.1.2, hp p.2.1 p.2.2,
      sq_nonneg ((h p.1.1-h p.1.2)-(h p.2.1-h p.2.2))]

/-- The deliberately coarse factor 16 works before any Fourier grouping.
It needs no probability-row premise for the true response. -/
theorem raw_second_error {n : ℕ} (C Cbar : RawMode n → ℝ) (θ h : Fin n → ℝ) :
    |Analytic.CosinePolynomial.second rawFrequencyReal C θ h -
      Analytic.CosinePolynomial.second rawFrequencyReal Cbar θ h| ≤
        16 * mass (C-Cbar) * ∑ i, h i^2 := by
  let test : RawMode n → ℝ := fun m => -Real.cos (Analytic.CosinePolynomial.phase (rawFrequencyReal m) θ) *
    (Analytic.CosinePolynomial.phase (rawFrequencyReal m) h)^2
  have ht (m : RawMode n) : |test m| ≤ 16 * ∑ i, h i^2 := by
    unfold test
    rw [abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg (Analytic.CosinePolynomial.phase (rawFrequencyReal m) h))]
    calc
      _ ≤ (Analytic.CosinePolynomial.phase (rawFrequencyReal m) h)^2 :=
        mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ _ := raw_phase_sq_le m h
  have hid : Analytic.CosinePolynomial.second rawFrequencyReal C θ h -
      Analytic.CosinePolynomial.second rawFrequencyReal Cbar θ h = ∑ m, (C m-Cbar m)*test m := by
    unfold Analytic.CosinePolynomial.second
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    unfold test
    ring
  rw [hid]
  have hp := pairing_bound (C-Cbar) test (16 * ∑ i, h i^2) ht
  simpa only [Pi.sub_apply, mul_assoc, mul_comm, mul_left_comm] using hp

end
end DiskCovering.Energy.Harmonic.HarmonicFourier
