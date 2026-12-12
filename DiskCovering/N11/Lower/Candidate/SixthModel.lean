module

public import DiskCovering.N11.Lower.Candidate.SixthSchema
public import DiskCovering.N11.Lower.Candidate.SixthRawInteger
public import DiskCovering.N11.Lower.Candidate.Perturbation
public import DiskCovering.Energy.Analytic.CosineGrouping

@[expose] public section

/-!
Actual Witness11 binding of the new finite Fourier data. This file proves
the 6642-to-703 and 81-to-37 regroupings for the actual proposal function.
-/

namespace DiskCovering.N11.Lower.Candidate.CandidateSixthModel11

open scoped BigOperators
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidatePerturbation11
open DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11
noncomputable section

/-- The canonicalizer is used only for its already-proved sign property.
No injectivity, surjectivity, mode ordering or list traversal invariant is
needed for either grouping theorem. -/
theorem signed_of_canonical (raw a : Energy.Harmonic.HarmonicFourier.Frequency 9)
    (h : a = Energy.Harmonic.HarmonicFourier.canonical raw) : raw = a ∨ raw = -a := by
  rcases Energy.Harmonic.HarmonicFourier.canonical_eq_or_neg raw with hp | hn
  · exact Or.inl (h.trans hp).symm
  · apply Or.inr
    rw [h, hn]
    simp

theorem raw_facts (cert : Certificate) (hc : checkRawBinding cert = true) :
    (∀ r : Raw, frequency cert (rawMode cert r) =
      Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.rawFrequency r)) ∧
    (∀ m : Mode, cert.coefficient.get m =
      ∑ r : Raw, if rawMode cert r = m then rawCoefficient r else 0) ∧
    (∀ p : Anchor × Anchor,
      frequency cert (cert.rodMode.get (rodPairMode cert p)) =
        Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2)) ∧
    (∀ m : RodMode, ∀ e : Edge, (cert.rodCoefficient.get m).get e =
      ∑ p : Anchor × Anchor, if rodPairMode cert p = m then rodPairCoefficient e p else 0) := by
  simpa only [checkRawBinding, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc

/-- Both sides read the same rational weights, response and target from
CandidateWitness11; this is an algebraic identity, not a new enclosure. -/
theorem rawCoefficient_binding (r : Raw) :
    (rawCoefficient r : ℝ) = proposalRawCoefficients r := by
  cases r with
  | inl p =>
      simp [rawCoefficient, proposalRawCoefficients,
        DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients,
        Energy.Harmonic.HarmonicTensorBounds.quadraticMoment, Energy.Harmonic.HarmonicTensorBounds.weighted,
        Energy.Harmonic.HarmonicTensorBounds.quadratic, Energy.Harmonic.HarmonicTensorBounds.tensor,
        proposal_weights_binding, proposal_difference_binding,
        Rat.cast_sum, mul_assoc]
  | inr p =>
      simp [rawCoefficient, proposalRawCoefficients,
        DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients,
        Energy.Harmonic.HarmonicTensorBounds.quarticMoment, Energy.Harmonic.HarmonicTensorBounds.weighted,
        Energy.Harmonic.HarmonicTensorBounds.quartic, Energy.Harmonic.HarmonicTensorBounds.quadratic,
        Energy.Harmonic.HarmonicTensorBounds.tensor, proposal_weights_binding,
        proposal_difference_binding, Rat.cast_sum, mul_assoc]

def mergedHessian (cert : Certificate) (θ : Angle) (h : Fin 8 → ℝ) : ℝ :=
  ∑ m : Mode, -(cert.coefficient.get m : ℝ) *
    Real.cos (Energy.Analytic.CosinePolynomial.phase (fun i => (frequency cert m i : ℝ)) θ) *
      (∑ i : Fin 8, (frequency cert m i.succ : ℝ)*h i)^2

theorem mergedHessian_binding (cert : Certificate)
    (hc : checkRawBinding cert = true) (θ : Angle) (h : Fin 8 → ℝ) :
    mergedHessian cert θ h =
      Energy.Simplex.SimplexBernstein.quadraticForm (hessian proposalRawCoefficients θ) h := by
  obtain ⟨hf,hC,_,_⟩ := raw_facts cert hc
  have hg := Energy.Analytic.CosinePolynomial.second_grouped (frequency cert)
    Energy.Harmonic.HarmonicFourier.rawFrequency (rawMode cert) cert.coefficient.get rawCoefficient hC
    (fun r => signed_of_canonical _ _ (hf r)) θ (anchorDirection h)
  rw [hessian_quadratic]
  have hraw : (fun r : Raw => (rawCoefficient r : ℝ)) = proposalRawCoefficients := by
    funext r
    exact rawCoefficient_binding r
  rw [hraw] at hg
  have hrawReal : Energy.Harmonic.HarmonicFourier.rawFrequencyReal (n := 9) =
      fun r i => (Energy.Harmonic.HarmonicFourier.rawFrequency r i : ℝ) := rfl
  rw [hrawReal]
  simpa only [mergedHessian, Energy.Analytic.CosinePolynomial.second, phase_direction] using hg

def mergedRod (cert : Certificate) (θ : Angle) (e : Edge) : ℝ :=
  ∑ m : RodMode, ((cert.rodCoefficient.get m).get e : ℝ) *
    Real.cos (Energy.Analytic.CosinePolynomial.phase
      (fun i => (frequency cert (cert.rodMode.get m) i : ℝ)) θ)

theorem mergedRod_binding (cert : Certificate)
    (hc : checkRawBinding cert = true) (θ : Angle) (e : Edge) :
    mergedRod cert θ e =
      sqDist (realization proposalResponse θ (edges e).1)
        (realization proposalResponse θ (edges e).2) := by
  obtain ⟨_,_,hf,hC⟩ := raw_facts cert hc
  have hg := Energy.Analytic.CosinePolynomial.evaluate_grouped
    (fun m => frequency cert (cert.rodMode.get m))
    (fun p : Anchor × Anchor => Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2)
    (rodPairMode cert) (fun m => (cert.rodCoefficient.get m).get e)
    (rodPairCoefficient e) (fun m => hC m e)
    (fun p => signed_of_canonical _ _ (hf p)) θ
  change mergedRod cert θ e = _ at hg
  rw [hg, rod_quadratic]
  simp only [rodPairCoefficient, Rat.cast_mul,
    show ∀ p : Anchor × Anchor,
      Energy.Analytic.CosinePolynomial.phase (fun i => (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2 i : ℝ)) θ =
        θ p.1-θ p.2 from fun p => Energy.Harmonic.HarmonicFourier.pair_phase p.1 p.2 θ]
  simp [Energy.Harmonic.HarmonicFourier.quadratic, Fintype.sum_prod_type, proposal_difference_binding]


end
end DiskCovering.N11.Lower.Candidate.CandidateSixthModel11
