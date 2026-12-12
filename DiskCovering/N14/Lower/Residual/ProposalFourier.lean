module

public import DiskCovering.N14.Lower.Residual.ProposalCertificate
public import DiskCovering.Energy.Harmonic.HarmonicFourier

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.ProposalFourier
open Energy.Graph (weightedEnergy)
open scoped BigOperators

def rawFrequency {b : ℕ} (pair : Fin b × Fin b) (j : Fin b) : ℤ :=
  (if pair.1=j then 1 else 0) - (if pair.2=j then 1 else 0)

def rawCoefficient {b n e : ℕ} (c : DiskCovering.N14.Lower.Residual.Proposal.Certificate b n e)
    (pair : Fin b × Fin b) : ℚ :=
  ∑ k, c.weight k *
    (c.response (c.edges k).1 pair.1-c.response (c.edges k).2 pair.1) *
    (c.response (c.edges k).1 pair.2-c.response (c.edges k).2 pair.2)

structure Modes (b m : ℕ) where
  frequency : Fin m → Fin b → ℤ
  index : Fin b × Fin b → Fin m

def check {b m : ℕ} (M : Modes b m) : Bool := decide (
  ∀ pair, rawFrequency pair = M.frequency (M.index pair) ∨
    rawFrequency pair = -M.frequency (M.index pair))

def coefficient {b n e m : ℕ} (c : DiskCovering.N14.Lower.Residual.Proposal.Certificate b n e) (M : Modes b m)
    (k : Fin m) : ℚ :=
  ∑ pair, if M.index pair = k then rawCoefficient c pair else 0

theorem raw_phase {b : ℕ} (pair : Fin b × Fin b) (theta : Fin b → ℝ) :
    Energy.Analytic.CosinePolynomial.phase (fun j => (rawFrequency pair j : ℝ)) theta =
      theta pair.1-theta pair.2 := by
  have h (j : Fin b) : (rawFrequency pair j : ℝ) =
      (if pair.1=j then 1 else 0) - (if pair.2=j then 1 else 0) := by
    simp only [rawFrequency, Int.cast_sub]
    split_ifs <;> norm_num
  simp only [Energy.Analytic.CosinePolynomial.phase, h, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, one_mul]
  simp

/-- The actual proposal, not an unrelated supplied function, expands into
the pair-frequency cosine sum. Both coordinates use the same response row. -/
theorem raw_energy {b n e : ℕ} (c : DiskCovering.N14.Lower.Residual.Proposal.Certificate b n e)
    (theta : Fin b → ℝ) :
    weightedEnergy c.edges (fun k => (c.weight k : ℝ))
      (DiskCovering.N14.Lower.Residual.Proposal.point c (fun j => (Real.cos (theta j), Real.sin (theta j)))) =
    ∑ pair : Fin b × Fin b, (rawCoefficient c pair : ℝ) *
      Real.cos (theta pair.1-theta pair.2) := by
  let T : Fin n → Fin b → ℝ := fun v j => c.response v j
  have hpoint : DiskCovering.N14.Lower.Residual.Proposal.point c (fun j => (Real.cos (theta j), Real.sin (theta j))) =
      Energy.Harmonic.HarmonicFourier.realization T theta := by
    rfl
  rw [hpoint]
  unfold weightedEnergy
  simp_rw [Energy.Harmonic.HarmonicFourier.rod_quadratic, Energy.Harmonic.HarmonicFourier.quadratic,
    Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  let term (k : Fin e) (i j : Fin b) : ℝ :=
    (c.weight k : ℝ)*Energy.Harmonic.HarmonicFourier.difference c.edges T k i *
      Energy.Harmonic.HarmonicFourier.difference c.edges T k j*Real.cos (theta i-theta j)
  have hterm (k : Fin e) (i j : Fin b) :
      (c.weight k : ℝ)*(Energy.Harmonic.HarmonicFourier.difference c.edges T k i *
        Energy.Harmonic.HarmonicFourier.difference c.edges T k j*Real.cos (theta i-theta j)) =
      term k i j := by dsimp [term]; ring
  simp_rw [hterm]
  calc
    _ = ∑ i, ∑ k, ∑ j, term k i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, term k i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [rawCoefficient, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
        Finset.sum_mul, term, Energy.Harmonic.HarmonicFourier.difference, T]

/-- Opposite frequencies merge by the evenness of cosine. The actual
coefficient of every mode is reconstructed from all original weighted rods. -/
theorem energy_eq {b n e m : ℕ} (c : DiskCovering.N14.Lower.Residual.Proposal.Certificate b n e)
    (M : Modes b m) (hM : check M = true) (theta : Fin b → ℝ) :
    weightedEnergy c.edges (fun k => (c.weight k : ℝ))
      (DiskCovering.N14.Lower.Residual.Proposal.point c (fun j => (Real.cos (theta j), Real.sin (theta j)))) =
    Energy.Analytic.CosinePolynomial.evaluate (fun k j => (M.frequency k j : ℝ))
      (fun k => (coefficient c M k : ℝ)) theta := by
  rw [raw_energy]
  symm
  have h := Energy.Analytic.CosinePolynomial.evaluate_grouped M.frequency rawFrequency M.index
    (coefficient c M) (rawCoefficient c) (fun _ => rfl)
    (of_decide_eq_true hM) theta
  simpa only [raw_phase] using h

/-- Remove exactly the fixed zero anchor angle, retaining every original
frequency and coefficient. This is a coordinate restriction, not a symmetry
restriction on the remaining angles. -/
theorem reduced_energy_eq {d n e m : ℕ} (c : DiskCovering.N14.Lower.Residual.Proposal.Certificate (d+1) n e)
    (M : Modes (d+1) m) (hM : check M = true) (theta : Fin d → ℝ) :
    weightedEnergy c.edges (fun k => (c.weight k : ℝ))
      (DiskCovering.N14.Lower.Residual.Proposal.point c (fun j =>
        (Real.cos ((Fin.cons 0 theta : Fin (d+1) → ℝ) j),
          Real.sin ((Fin.cons 0 theta : Fin (d+1) → ℝ) j)))) =
    Energy.Analytic.CosinePolynomial.evaluate (fun k j => (M.frequency k j.succ : ℝ))
      (fun k => (coefficient c M k : ℝ)) theta := by
  rw [energy_eq c M hM]
  unfold Energy.Analytic.CosinePolynomial.evaluate
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  simp [Energy.Analytic.CosinePolynomial.phase, Fin.sum_univ_succ]

end DiskCovering.N14.Lower.Residual.ProposalFourier
