module

public import DiskCovering.N11.Lower.Candidate.Semantics
public import DiskCovering.N11.Lower.Candidate.SixthRawPolynomial
public import DiskCovering.Energy.Analytic.BernsteinCosine

@[expose] public section

/-! Actual-input consequences of the response enclosure. The true response
is constructed by CandidateSemantics11; coefficient error bounds below do
not postulate probability rows of that true response. -/

namespace DiskCovering.N11.CandidatePerturbation11
open scoped BigOperators
open Candidate CandidateSemantics11
open HarmonicTensorBounds
noncomputable section

abbrev proposalResponse : Matrix (Fin 20) Anchor ℝ :=
  CandidateResponse11.scaled CandidateResponse11.actual.response CandidateResponse11.q

def difference (T : Matrix (Fin 20) Anchor ℝ) (e : Edge) : Anchor → ℝ :=
  HarmonicFourier.difference edges (fullResponse T) e

theorem fullResponse_mass (T : Matrix (Fin 20) Anchor ℝ)
    (hT : HarmonicResponse.rowNorm T ≤ 1) (v : Node) : mass (fullResponse T v) ≤ 1 := by
  refine Fin.addCases (m := 9) (n := 20) (fun i => ?_) (fun i => ?_) v
  · simp [mass, fullResponse, apply_ite]
  · simpa [mass, fullResponse] using (HarmonicResponse.row_sum_le T i).trans hT

theorem fullResponse_error (T Tbar : Matrix (Fin 20) Anchor ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hT : HarmonicResponse.rowNorm (T-Tbar) ≤ ε) (v : Node) :
    mass (fullResponse T v - fullResponse Tbar v) ≤ ε := by
  refine Fin.addCases (m := 9) (n := 20) (fun i => ?_) (fun i => ?_) v
  · simpa [mass, fullResponse] using hε
  · simpa [mass, fullResponse] using (HarmonicResponse.row_sum_le (T-Tbar) i).trans hT

theorem difference_bounds (T Tbar : Matrix (Fin 20) Anchor ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (hbar : HarmonicResponse.rowNorm Tbar ≤ 1)
    (hT : HarmonicResponse.rowNorm (T-Tbar) ≤ ε) (e : Edge) :
    mass (difference Tbar e) ≤ 2 ∧ mass (difference T e) ≤ 3 ∧
      mass (difference T e - difference Tbar e) ≤ 2*ε := by
  have hbarD : mass (difference Tbar e) ≤ 2 := by
    have hm := mass_sub_le (fullResponse Tbar (edges e).1) (fullResponse Tbar (edges e).2)
    have h1 := fullResponse_mass Tbar hbar (edges e).1
    have h2 := fullResponse_mass Tbar hbar (edges e).2
    change mass (difference Tbar e) ≤ _ at hm
    linarith
  have hd : mass (difference T e - difference Tbar e) ≤ 2*ε := by
    have hid : difference T e - difference Tbar e =
        (fullResponse T (edges e).1 - fullResponse Tbar (edges e).1) -
          (fullResponse T (edges e).2 - fullResponse Tbar (edges e).2) := by
      funext j
      simp only [difference, HarmonicFourier.difference, Pi.sub_apply]
      ring
    rw [hid]
    have hm := mass_sub_le
      (fullResponse T (edges e).1 - fullResponse Tbar (edges e).1)
      (fullResponse T (edges e).2 - fullResponse Tbar (edges e).2)
    have h1 := fullResponse_error T Tbar hε hT (edges e).1
    have h2 := fullResponse_error T Tbar hε hT (edges e).2
    linarith
  refine ⟨hbarD, ?_, hd⟩
  have hm := mass_le_mass_sub_add (difference T e) (difference Tbar e)
  linarith

/-- All error conclusions are for the actual shared graph and the same
fixed dyadic proposal. Only the true weight enclosure is root-dependent. -/
theorem actual_response_tensor_bounds (w : Edge → ℝ)
    (hroot : ∀ e, |w e - CandidateResponse11.weights CandidateResponse11.actual e| ≤ 1/10^35)
    (hcheck : CandidateResponse11.checkResponse11 CandidateResponse11.actual = true) :
    ∃ T : Matrix (Fin 20) Anchor ℝ,
      (∀ θ, AnchorAgreement (realization T θ) θ) ∧
      (∀ θ v, v ∉ anchorSet → balancedAt w (realization T θ) v) ∧
      (∀ e, mass (difference proposalResponse e) ≤ 2 ∧ mass (difference T e) ≤ 3 ∧
        mass (difference T e - difference proposalResponse e) ≤ 2/10^20) ∧
      (∀ e, mass (quadratic (difference T e) - quadratic (difference proposalResponse e)) ≤ 10/10^20 ∧
        mass (quartic (difference T e) - quartic (difference proposalResponse e)) ≤ 130/10^20) := by
  obtain ⟨T, herr, ha, hf⟩ := actual_response_from_check w hroot hcheck
  obtain ⟨_, _, _, hprob⟩ := CandidateResponse11.bounds_of_check hcheck
  have hd e := difference_bounds T proposalResponse (by norm_num : (0 : ℝ) ≤ 1/10^20)
    (by norm_num : (1/10^20 : ℝ) ≤ 1/2) hprob herr e
  refine ⟨T, ha, hf, ?_, ?_⟩
  · intro e
    simpa only [mul_one_div] using hd e
  · intro e
    obtain ⟨hb, ht, he⟩ := hd e
    simpa only [mul_one_div] using rod_tensor_errors (difference T e)
      (difference proposalResponse e) (1/10^20) (by norm_num) ht hb he

theorem quadratic_value_error (f fbar : Anchor → ℝ) (θ : Angle) :
    |HarmonicFourier.quadratic f θ - HarmonicFourier.quadratic fbar θ| ≤
      mass (quadratic f - quadratic fbar) := by
  have hp := pairing_bound (quadratic f-quadratic fbar)
    (fun p : Anchor × Anchor => Real.cos (θ p.1-θ p.2)) 1
    (fun p => Real.abs_cos_le_one _)
  have hid : HarmonicFourier.quadratic f θ - HarmonicFourier.quadratic fbar θ =
      ∑ p : Anchor × Anchor, (quadratic f p-quadratic fbar p) * Real.cos (θ p.1-θ p.2) := by
    simp [HarmonicFourier.quadratic, quadratic, tensor, Fintype.sum_prod_type,
      sub_mul, Finset.sum_sub_distrib]
  rw [hid]
  simpa only [Pi.sub_apply, mul_one] using hp

theorem proposal_difference_binding (e : Edge) (i : Anchor) :
    difference proposalResponse e i = (proposalDifference e i : ℝ) := by
  simp [difference, HarmonicFourier.difference, proposalDifference, rationalResponse_cast]

theorem proposal_weights_binding (e : Edge) :
    CandidateResponse11.weights CandidateResponse11.actual e = (proposalWeights e : ℝ) := by
  simp [CandidateResponse11.weights, proposalWeights]

theorem rod_quadratic (T : Matrix (Fin 20) Anchor ℝ) (θ : Angle) (e : Edge) :
    sqDist (realization T θ (edges e).1) (realization T θ (edges e).2) =
      HarmonicFourier.quadratic (difference T e) θ := by
  exact HarmonicFourier.rod_quadratic edges (fullResponse T) θ e

/-- Concrete coefficient and squared-rod perturbation bounds. The true
weights, their normalization and their enclosure of the same radius remain
explicit root facts. Neither a true response nor a global error bound is
an input. The conservative rod constant is 10 rather than 8. -/
theorem actual_coefficient_bounds (w : Edge → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hroot : ∀ e, |w e-CandidateResponse11.weights CandidateResponse11.actual e| ≤ 1/10^35)
    (htarget : |radius^2-(proposalSquaredRadius : ℝ)| ≤ 1/10^20)
    (hcheck : CandidateResponse11.checkResponse11 CandidateResponse11.actual = true) :
    ∃ T : Matrix (Fin 20) Anchor ℝ,
      (∀ θ, AnchorAgreement (realization T θ) θ) ∧
      (∀ θ v, v ∉ anchorSet → balancedAt w (realization T θ) v) ∧
      (∀ θ e, |sqDist (realization T θ (edges e).1) (realization T θ (edges e).2) -
        sqDist (realization proposalResponse θ (edges e).1) (realization proposalResponse θ (edges e).2)|
          ≤ 10/10^20) ∧
      mass (CandidateSixthTensor11.strengthenedCoefficients w (difference T) (radius^2) -
        CandidateSixthTensor11.strengthenedCoefficients (CandidateResponse11.weights CandidateResponse11.actual)
          (difference proposalResponse) (proposalSquaredRadius : ℝ)) ≤ 2000/10^20 := by
  obtain ⟨T, ha, hf, hD, he⟩ := actual_response_tensor_bounds w hroot hcheck
  refine ⟨T, ha, hf, ?_, ?_⟩
  · intro θ e
    rw [rod_quadratic, rod_quadratic]
    exact (quadratic_value_error (difference T e) (difference proposalResponse e) θ).trans (he e).1
  · have hb : (1/8 : ℝ) + 1/10^20 ≤ (proposalSquaredRadius : ℝ) := by
      norm_num [proposalSquaredRadius, CandidateWitness11.target, CandidateResponse11.q,
        CandidateWitness11.scale]
    have hr : (1/8 : ℝ) ≤ radius^2 := by
      have h := (abs_le.mp htarget).1
      linarith
    have hdw e : |w e-CandidateResponse11.weights CandidateResponse11.actual e| ≤ (1/10^20 : ℝ) :=
      (hroot e).trans (by norm_num)
    have hc := CandidateSixthTensor11.strengthened_coefficient_error w
      (CandidateResponse11.weights CandidateResponse11.actual) (difference T) (difference proposalResponse)
      radius (proposalSquaredRadius : ℝ) (1/10^20) (by simp)
      (by norm_num) (by norm_num) hw hsum hdw
      (fun e => (hD e).2.1) (fun e => (hD e).1)
      (fun e => by simpa only [mul_one_div] using (hD e).2.2)
      hr (by linarith) htarget
    simpa only [mul_one_div] using hc

def proposalRawCoefficients : HarmonicFourier.RawMode 9 → ℝ :=
  CandidateSixthTensor11.strengthenedCoefficients (CandidateResponse11.weights CandidateResponse11.actual)
    (difference proposalResponse) (proposalSquaredRadius : ℝ)

def anchorDirection (h : Fin 8 → ℝ) : Angle := Fin.cases 0 h

theorem direction_square_sum (h : Fin 8 → ℝ) :
    (∑ i, anchorDirection h i^2) = ∑ i, h i^2 := by
  rw [Fin.sum_univ_succ]
  simp [anchorDirection]

theorem phase_direction (a : Angle) (h : Fin 8 → ℝ) :
    CosinePolynomial.phase a (anchorDirection h) = ∑ i, a i.succ * h i := by
  unfold CosinePolynomial.phase
  rw [Fin.sum_univ_succ]
  simp [anchorDirection]

/-- The actual eight-coordinate Hessian, with theta_0 fixed. -/
def hessian (C : HarmonicFourier.RawMode 9 → ℝ) (θ : Angle) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ m, (-C m * Real.cos (CosinePolynomial.phase (HarmonicFourier.rawFrequencyReal m) θ)) •
    BernsteinCosine.rankOne (fun i => HarmonicFourier.rawFrequencyReal m i.succ)

theorem hessian_quadratic (C : HarmonicFourier.RawMode 9 → ℝ) (θ : Angle) (h : Fin 8 → ℝ) :
    SimplexBernstein.quadraticForm (hessian C θ) h =
      CosinePolynomial.second HarmonicFourier.rawFrequencyReal C θ (anchorDirection h) := by
  unfold hessian
  rw [BernsteinCosine.quadraticForm_sum_smul]
  simp only [CosinePolynomial.second, phase_direction]

/-- Single-sided finite coefficient bounds already include every rounding and
analytic approximation error. Only the true/proposal perturbation remains. -/
theorem curvature_budget :
    (1/10000 : ℝ) - 32000/10^20 > hessianLowerBound := by
  norm_num [hessianLowerBound, CandidateInput.hessianLowerBound]

theorem rod_budget :
    (10/10^20 : ℝ) + rodSquaredFactor*(1/10^20) < 1/1000 := by
  norm_num [rodSquaredFactor, CandidateInput.rodSquaredFactor]

theorem raw_targetVariance (w : Edge → ℝ) (T : Matrix (Fin 20) Anchor ℝ)
    (hsum : ∑ e, w e = 1) (θ : Angle) :
    targetVarianceGap edges w (realization T θ) radius varianceCoefficient =
      CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal
        (CandidateSixthTensor11.strengthenedCoefficients w (difference T) (radius^2)) θ + ((1/6 : ℝ)-1)*radius^2 := by
  have hc : varianceCoefficient = (1/6 : ℝ) := by
    norm_num [varianceCoefficient, CandidateInput.varianceCoefficient]
  rw [hc]
  exact CandidateSixthRaw11.raw_targetVariance edges w (fullResponse T) θ radius
    (ne_of_gt radius_positive) hsum

/-- This is a uniform error estimate for actual directional second
derivatives, derived from the same finite response check. It is not the
positive-curvature theorem: the proposal's 45 quadratic matrices still have to be
bound to their exact polynomial. -/
theorem actual_hessian_error (w : Edge → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hroot : ∀ e, |w e-CandidateResponse11.weights CandidateResponse11.actual e| ≤ 1/10^35)
    (htarget : |radius^2-(proposalSquaredRadius : ℝ)| ≤ 1/10^20)
    (hcheck : CandidateResponse11.checkResponse11 CandidateResponse11.actual = true) :
    ∃ T : Matrix (Fin 20) Anchor ℝ,
      (∀ θ, AnchorAgreement (realization T θ) θ) ∧
      (∀ θ v, v ∉ anchorSet → balancedAt w (realization T θ) v) ∧
      (∀ θ e, |sqDist (realization T θ (edges e).1) (realization T θ (edges e).2) -
        sqDist (realization proposalResponse θ (edges e).1) (realization proposalResponse θ (edges e).2)|
          ≤ 10/10^20) ∧
      (∀ θ h, |CosinePolynomial.second HarmonicFourier.rawFrequencyReal
        (CandidateSixthTensor11.strengthenedCoefficients w (difference T) (radius^2)) θ h -
          CosinePolynomial.second HarmonicFourier.rawFrequencyReal proposalRawCoefficients θ h| ≤
        (32000/10^20) * ∑ i, h i^2) := by
  obtain ⟨T, ha, hf, hrod, hcoeff⟩ := actual_coefficient_bounds w hw hsum hroot htarget hcheck
  refine ⟨T, ha, hf, hrod, ?_⟩
  intro θ h
  have h0 : 0 ≤ ∑ i, h i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 16)
  have hh := mul_le_mul_of_nonneg_right hm h0
  have he := HarmonicFourier.raw_second_error
    (CandidateSixthTensor11.strengthenedCoefficients w (difference T) (radius^2)) proposalRawCoefficients θ h
  change 16 * mass (_-proposalRawCoefficients) * (∑ i, h i^2) ≤ _ at hh
  exact he.trans (hh.trans_eq (by ring))

theorem actual_hessian_error_eight (w : Edge → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hroot : ∀ e, |w e-CandidateResponse11.weights CandidateResponse11.actual e| ≤ 1/10^35)
    (htarget : |radius^2-(proposalSquaredRadius : ℝ)| ≤ 1/10^20)
    (hcheck : CandidateResponse11.checkResponse11 CandidateResponse11.actual = true) :
    ∃ T : Matrix (Fin 20) Anchor ℝ,
      (∀ θ, AnchorAgreement (realization T θ) θ) ∧
      (∀ θ v, v ∉ anchorSet → balancedAt w (realization T θ) v) ∧
      (∀ θ e, |sqDist (realization T θ (edges e).1) (realization T θ (edges e).2) -
        sqDist (realization proposalResponse θ (edges e).1) (realization proposalResponse θ (edges e).2)|
          ≤ 10/10^20) ∧
      (∀ θ h, |SimplexBernstein.quadraticForm (hessian
        (CandidateSixthTensor11.strengthenedCoefficients w (difference T) (radius^2)) θ) h -
          SimplexBernstein.quadraticForm (hessian proposalRawCoefficients θ) h| ≤
        (32000/10^20) * ∑ i, h i^2) := by
  obtain ⟨T, ha, hf, hrod, hh⟩ := actual_hessian_error w hw hsum hroot htarget hcheck
  refine ⟨T, ha, hf, hrod, ?_⟩
  intro θ h
  simpa only [← hessian_quadratic, direction_square_sum] using hh θ (anchorDirection h)

end
end DiskCovering.N11.CandidatePerturbation11
