module

public import DiskCovering.N26.Lower.Candidate.Hessian.Perturbation
public import DiskCovering.N26.Lower.Candidate.ResponseData

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Harmonic.HarmonicFourier
noncomputable section

def directionalFactor (α : Frequency 16) (θ h : Anchor → ℝ) : ℝ :=
  -Real.cos (integerPhase α θ)*(integerPhase α h)^2

theorem canonical_directionalFactor (α : Frequency 16) (θ h : Anchor → ℝ) :
    directionalFactor (canonical α) θ h=directionalFactor α θ h := by
  unfold directionalFactor
  rw [canonical_cosine]
  rcases canonical_eq_or_neg α with hp|hn
  · rw [hp]
  · simp [hn,integerPhase,Finset.sum_neg_distrib]

def groupedSecond (c : Frequency 16 →₀ ℚ) (θ h : Anchor → ℝ) : ℝ :=
  Finsupp.linearCombination ℚ (fun α => directionalFactor α θ h) c

def proposalCoeffs : Frequency 16 →₀ ℚ := coefficients
  (DiskCovering.N26.Lower.Candidate.Response.weight DiskCovering.N26.Lower.Candidate.Response.proposal) (DiskCovering.N26.Lower.Candidate.Response.coord DiskCovering.N26.Lower.Candidate.Response.proposal)
  (DiskCovering.N26.Lower.Candidate.Response.target DiskCovering.N26.Lower.Candidate.Response.proposal) (1/7)

/-- The full dyadic network polynomial generates every canonical frequency.
    Pair and fourth-order modes of opposite sign have identical directional
    Hessians, including the zero frequency, whose factor is identically zero. -/
theorem groupedSecond_eq (w : Rod → ℚ) (D : Rod → Anchor → ℚ) (s : ℚ)
    (θ h : Anchor → ℝ) :
    groupedSecond (coefficients w D s (1/7)) θ h =
      Energy.Analytic.CosinePolynomial.second rawFrequencyReal
        (moments (fun e => (w e:ℝ)) (fun e i => (D e i:ℝ)) (s:ℝ)) θ h := by
  unfold groupedSecond coefficients quadraticCoefficients quarticCoefficients
  simp only [map_add,map_sum,Finsupp.linearCombination_single,
    canonical_directionalFactor,Rat.smul_def]
  unfold Energy.Analytic.CosinePolynomial.second
  rw [Fintype.sum_sum_type]
  simp only [moments,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul]
  have qeval (p : Anchor × Anchor) :
      Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal (.inl p)) θ = integerPhase (pairFrequency p.1 p.2) θ := rfl
  have qdir (p : Anchor × Anchor) :
      Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal (.inl p)) h = integerPhase (pairFrequency p.1 p.2) h := rfl
  have feval (p : (Anchor × Anchor) × (Anchor × Anchor)) :
      Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal (.inr p)) θ =
        integerPhase (fourthFrequency p.1.1 p.1.2 p.2.1 p.2.2) θ := rfl
  have fdir (p : (Anchor × Anchor) × (Anchor × Anchor)) :
      Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal (.inr p)) h =
        integerPhase (fourthFrequency p.1.1 p.1.2 p.2.1 p.2.2) h := rfl
  simp_rw [qeval,qdir,feval,fdir]
  apply congrArg₂ (·+·)
  · simp only [Energy.Harmonic.HarmonicTensorBounds.quadraticMoment,Energy.Harmonic.HarmonicTensorBounds.weighted,
      Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.tensor,Fintype.sum_prod_type,
      Finset.mul_sum,Finset.sum_mul,←Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    push_cast
    dsimp [directionalFactor]
    ring
  · simp only [Energy.Harmonic.HarmonicTensorBounds.quarticMoment,Energy.Harmonic.HarmonicTensorBounds.weighted,
      Energy.Harmonic.HarmonicTensorBounds.quartic,Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.tensor,
      Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,←Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro e _
    push_cast
    dsimp [directionalFactor]
    ring

theorem proposal_second_eq (θ h : Anchor → ℝ) : groupedSecond proposalCoeffs θ h =
    Energy.Analytic.CosinePolynomial.second rawFrequencyReal
      (moments (fun e => (DiskCovering.N26.Lower.Candidate.Response.weight DiskCovering.N26.Lower.Candidate.Response.proposal e:ℝ))
        (fun e i => (DiskCovering.N26.Lower.Candidate.Response.coord DiskCovering.N26.Lower.Candidate.Response.proposal e i:ℝ)) (DiskCovering.N26.Lower.Candidate.Response.target DiskCovering.N26.Lower.Candidate.Response.proposal)) θ h :=
  groupedSecond_eq _ _ _ θ h

end
end DiskCovering.N26.Lower.Candidate.Hessian
