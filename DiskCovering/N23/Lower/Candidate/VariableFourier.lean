module

public import DiskCovering.N23.Lower.Candidate.VariablePenalty
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial

@[expose] public section

/-! Exact Fourier expansion with the 99 individual penalties retained.
No rounding, mode enumeration, or matrix proposal enters these identities. -/
namespace DiskCovering.N23.Candidate.VariableFourier
open scoped BigOperators
open HarmonicFourier
noncomputable section

variable {n : ℕ} {E V : Type*} [Fintype E]

def coefficient (w : E → ℝ) (D : E → Fin n → ℝ)
    (r : ℝ) (c : E → ℝ) : RawMode n → ℝ := Sum.elim
  (fun p => ∑ e, w e*(1-2*c e)*D e p.1*D e p.2)
  (fun p => ∑ e, w e*(c e/r^2)*
    D e p.1.1*D e p.1.2*D e p.2.1*D e p.2.2)

def constant (w : E → ℝ) (r : ℝ) (c : E → ℝ) : ℝ :=
  r^2*((∑ e, w e*c e)-1)

theorem raw_evaluate (w : E → ℝ) (D : E → Fin n → ℝ)
    (r : ℝ) (c : E → ℝ) (θ : Fin n → ℝ) :
    CosinePolynomial.evaluate rawFrequencyReal (coefficient w D r c) θ =
      (∑ e, w e*(1-2*c e)*quadratic (D e) θ) +
      ∑ e, w e*(c e/r^2)*quartic (D e) θ := by
  unfold CosinePolynomial.evaluate coefficient
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, raw_phase_pair, raw_phase_fourth,
    Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [quadratic, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [quartic, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem expansion (edges : E → V × V) (w : E → ℝ)
    (T : V → Fin n → ℝ) (θ : Fin n → ℝ) (r : ℝ) (c : E → ℝ)
    (hr : r ≠ 0) :
    VariablePenalty.gap edges w (realization T θ) r c =
      CosinePolynomial.evaluate rawFrequencyReal
        (coefficient w (difference edges T) r c) θ + constant w r c := by
  have ht (e : E) :
      w e*quadratic (difference edges T e) θ +
        w e*(c e/r^2)*(quadratic (difference edges T e) θ-r^2)^2 =
      w e*(1-2*c e)*quadratic (difference edges T e) θ +
        w e*(c e/r^2)*quartic (difference edges T e) θ + r^2*(w e*c e) := by
    rw [← quadratic_sq]
    field_simp [hr]
    ring
  rw [raw_evaluate]
  unfold VariablePenalty.gap weightedEnergy
  simp_rw [rod_quadratic]
  calc
    _ = (∑ e, (w e*quadratic (difference edges T e) θ +
        w e*(c e/r^2)*(quadratic (difference edges T e) θ-r^2)^2))-r^2 := by
      rw [Finset.sum_add_distrib]
      ring
    _ = _ := by
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold constant
      ring

/-- Exact contacts and genuine nodal work give the actual first derivative
of the same Fourier polynomial. A small numerical gradient is not used. -/
theorem first_zero [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (T : V → Fin n → ℝ)
    (θ h : Fin n → ℝ) (r : ℝ) (c : E → ℝ) (hr : r ≠ 0)
    (hcontact : ∀ e, sqDist (realization T θ (edges e).1)
      (realization T θ (edges e).2) = r^2)
    (hwork : ∀ v, dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w (realization T θ)) v) (velocity T θ h v) = 0) :
    CosinePolynomial.first rawFrequencyReal
      (coefficient w (difference edges T) r c) θ h = 0 := by
  have hg : HasDerivAt
      (fun s => VariablePenalty.gap edges w
        (realization T (CosinePolynomial.line θ h s)) r c) 0 0 := by
    apply VariablePenalty.deriv_of_contacts_zero edges w
      (fun s => realization T (CosinePolynomial.line θ h s))
      (velocity T θ h) 0 r c
    · exact realization_line_zero_deriv_x T θ h
    · exact realization_line_zero_deriv_y T θ h
    · simpa only [CosinePolynomial.line_zero] using hcontact
    · simpa only [CosinePolynomial.line_zero] using hwork
  have hf := (CosinePolynomial.evaluate_line_deriv rawFrequencyReal
    (coefficient w (difference edges T) r c) θ h 0).add_const (constant w r c)
  have heq : (fun s => VariablePenalty.gap edges w
      (realization T (CosinePolynomial.line θ h s)) r c) =
      (fun s => CosinePolynomial.evaluate rawFrequencyReal
        (coefficient w (difference edges T) r c) (CosinePolynomial.line θ h s) +
        constant w r c) := by
    funext s
    exact expansion edges w T (CosinePolynomial.line θ h s) r c hr
  rw [heq] at hg
  simpa only [CosinePolynomial.line_zero] using hf.unique hg

/-- Tensor coefficient error controls the complete continuous Hessian.
The bound is uniform in all real angles and does not presume symmetry. -/
theorem second_error (C Cbar : RawMode n → ℝ) (θ h : Fin n → ℝ) :
    |CosinePolynomial.second rawFrequencyReal C θ h -
      CosinePolynomial.second rawFrequencyReal Cbar θ h| ≤
        16*HarmonicTensorBounds.mass (C-Cbar)*(∑ i, h i^2) :=
  HarmonicFourier.raw_second_error C Cbar θ h

end
end DiskCovering.N23.Candidate.VariableFourier
