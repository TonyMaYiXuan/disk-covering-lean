module

public import DiskCovering.N11.Lower.Candidate.Stationarity

@[expose] public section

/-! Close the N11 candidate lower-bound chain from the same-root facts,
the existing response checker, and C2's continuous proposal bounds. -/

namespace DiskCovering.N11.Lower.Candidate.CandidateExtension11
open Root (radius_positive)
open Energy.Harmonic (targetVarianceGap targetVarianceGap_zero_of_contacts weightedRodLength weightedRodLength_pos_of_targetVarianceGap)
open Geometry.Basic (length length_sq sqNorm vsub)
open scoped BigOperators Matrix
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11 DiskCovering.N11.Lower.Candidate.CandidatePerturbation11 DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11
open DiskCovering.N11.Lower.Candidate.CandidateStationarity11
noncomputable section

private def lineDirection (θstar θ : Angle) : Fin 8 → ℝ :=
  fun i => θ i.succ - θstar i.succ

private def fullLineDirection (θstar θ : Angle) : Angle :=
  DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection (lineDirection θstar θ)

private theorem lineDirection_zero (θstar θ : Angle) :
    (fullLineDirection θstar θ) 0 = 0 := by
  simp [fullLineDirection, DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection]

private theorem angleLine_endpoint (θstar θ : Angle)
    (hθstar : θstar 0 = 0) (hθ : θ 0 = 0) :
    angleLine θstar (fullLineDirection θstar θ) 1 = θ := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [angleLine, fullLineDirection, DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection,
      hθstar, hθ]
  · intro j
    simp [angleLine, fullLineDirection, lineDirection,
      DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection]

private theorem proposal_curvature_transfer (w : Edge → ℝ)
    (T : Matrix (Fin 20) Anchor ℝ)
    (hproposal : ProposalDomainBounds)
    (herror : ∀ θ h, |Energy.Simplex.SimplexBernstein.quadraticForm
      (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian
      (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w
          (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.difference T) (radius^2)) θ) h -
      Energy.Simplex.SimplexBernstein.quadraticForm
        (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.proposalRawCoefficients θ) h|
      ≤ (32000/10^20) * ∑ i, h i^2)
    (θ : Angle) (hθ : OrderedDomain θ) (h : Fin 8 → ℝ) :
    0 ≤ Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
      (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w
        (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.difference T) (radius^2)) θ
      (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection h) := by
  let actual := DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian
    (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w
      (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.difference T) (radius^2)) θ
  let proposed := DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.proposalRawCoefficients θ
  let norm2 : ℝ := ∑ i, h i^2
  have hnorm : 0 ≤ norm2 := by
    dsimp [norm2]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hprop := hproposal.curvature θ hθ h
  have herr := herror θ h
  have hdiff : -((32000/10^20 : ℝ) * norm2) ≤
      Energy.Simplex.SimplexBernstein.quadraticForm actual h - Energy.Simplex.SimplexBernstein.quadraticForm proposed h :=
    (abs_le.mp herr).1
  have hmargin : (hessianLowerBound : ℝ) ≤
      (1/10000 : ℝ) - 32000/10^20 := by
    have hm := DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.curvature_budget
    linarith
  have hmargin' := mul_le_mul_of_nonneg_right hmargin hnorm
  have hqf : (hessianLowerBound : ℝ) * norm2 ≤
      Energy.Simplex.SimplexBernstein.quadraticForm actual h := by
    dsimp [actual, proposed, norm2] at hprop hdiff hmargin' ⊢
    linarith
  have hlb : 0 ≤ (hessianLowerBound : ℝ) * norm2 :=
    mul_nonneg hessianLowerBound_pos.le hnorm
  have hqf' := le_trans hlb hqf
  have hqf'' : 0 ≤ Energy.Simplex.SimplexBernstein.quadraticForm
      (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian
        (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w
          (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.difference T) (radius^2)) θ) h := by
    simpa [actual] using hqf'
  rw [DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian_quadratic
    (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w
      (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.difference T) (radius^2)) θ h] at hqf''
  exact hqf''

private theorem actual_rods_of_parts (T : Matrix (Fin 20) Anchor ℝ)
    (hproposal : ProposalDomainBounds)
    (hrodError : ∀ θ e, |sqDist (realization T θ (edges e).1)
      (realization T θ (edges e).2) -
      sqDist (realization DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.proposalResponse θ (edges e).1)
        (realization DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.proposalResponse θ (edges e).2)| ≤ 10/10^20)
    (htarget : |radius^2 - (DiskCovering.N11.Lower.Candidate.CandidateSemantics11.proposalSquaredRadius : ℝ)| ≤ 1/10^20)
    (θ : Angle) (hθ : OrderedDomain θ) (e : Edge) :
    length (vsub (realization T θ (edges e).1) (realization T θ (edges e).2))^2 ≤
      rodSquaredFactor * radius^2 := by
  have hp := hproposal.rods θ hθ e
  have he := (abs_le.mp (hrodError θ e)).2
  have ht := (abs_le.mp htarget).1
  have hproposalUpper : (DiskCovering.N11.Lower.Candidate.CandidateSemantics11.proposalSquaredRadius : ℝ) - radius^2 ≤
      1/10^20 := by linarith
  have hfactor := rodSquaredFactor_pos.le
  have hscale := mul_le_mul_of_nonneg_left hproposalUpper hfactor
  have hmargin := DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.rod_budget
  have hs : length (vsub (realization T θ (edges e).1)
      (realization T θ (edges e).2))^2 =
      sqDist (realization T θ (edges e).1) (realization T θ (edges e).2) := by
    simpa [sqNorm, vsub, sqDist] using
      length_sq (vsub (realization T θ (edges e).1) (realization T θ (edges e).2))
  rw [hs]
  have hmargin' : (10/10^20 : ℝ) +
      rodSquaredFactor * (1/10^20 : ℝ) < 1/1000 := by exact hmargin
  calc
    _ ≤ sqDist (realization DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.proposalResponse θ (edges e).1)
          (realization DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.proposalResponse θ (edges e).2) + 10/10^20 := by
      linarith
    _ ≤ rodSquaredFactor * (DiskCovering.N11.Lower.Candidate.CandidateSemantics11.proposalSquaredRadius : ℝ) -
          1/1000 + (10/10^20 : ℝ) := by linarith
    _ ≤ rodSquaredFactor * radius^2 +
          ((10/10^20 : ℝ) + rodSquaredFactor * (1/10^20 : ℝ)) -
          1/1000 := by linarith [hscale]
    _ ≤ rodSquaredFactor * radius^2 := by linarith [hmargin']

private theorem targetGap_nonneg_of_parts (w : Edge → ℝ) (θstar : Angle)
    (zstar : Node → Point) (hroot : RootHypotheses w θstar zstar)
    (hresponse : DiskCovering.N11.Lower.Candidate.CandidateResponse11.checkResponse11 DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual = true)
    (hproposal : ProposalDomainBounds)
    (T : Matrix (Fin 20) Anchor ℝ)
    (hTanchors : ∀ θ, AnchorAgreement (realization T θ) θ)
    (hTfree : ∀ θ v, v ∉ anchorSet → balancedAt w (realization T θ) v)
    (herror : ∀ θ h, |Energy.Simplex.SimplexBernstein.quadraticForm
      (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian
      (DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w
          (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.difference T) (radius^2)) θ) h -
      Energy.Simplex.SimplexBernstein.quadraticForm
        (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.hessian DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.proposalRawCoefficients θ) h|
      ≤ (32000/10^20) * ∑ i, h i^2)
    (θ : Angle) (hθ : OrderedDomain θ) :
    0 ≤ targetVarianceGap edges w (realization T θ) radius varianceCoefficient := by
  let dir := fullLineDirection θstar θ
  have hdir0 : dir 0 = 0 := lineDirection_zero θstar θ
  have hstart : angleLine θstar dir 0 = θstar := by
    funext i
    simp [angleLine]
  have hend : angleLine θstar dir 1 = θ :=
    angleLine_endpoint θstar θ hroot.domain.1 hθ.1
  have hdir : ∀ i : Anchor, dir i = θ i - θstar i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [dir, fullLineDirection, DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection,
        hroot.domain.1, hθ.1]
    · intro j
      simp [dir, fullLineDirection, lineDirection,
        DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection]
  have hline : ∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
      OrderedDomain (angleLine θstar dir t) := by
    intro t ht
    have ha : 0 ≤ 1-t := by linarith [ht.1, ht.2]
    have hb : 0 ≤ t := ht.1
    have hab : (1-t)+t=1 := by ring
    have hcv := DiskCovering.N11.Lower.Candidate.CandidateSemantics11.orderedDomain_convex
      (x := θstar) (y := θ) (a := 1-t) (b := t)
      hroot.domain hθ ha hb hab
    change OrderedDomain ((1-t) • θstar + t • θ) at hcv
    have hlin : angleLine θstar dir t = (1-t) • θstar + t • θ := by
      funext i
      rw [angleLine, hdir i]
      change θstar i + t * (θ i - θstar i) =
        (1-t) * θstar i + t * θ i
      ring
    simpa only [hlin] using hcv
  let freq : Energy.Harmonic.HarmonicFourier.RawMode 9 → Anchor → ℝ :=
    Energy.Harmonic.HarmonicFourier.rawFrequencyReal (n := 9)
  let coeff := DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11.strengthenedCoefficients w
    (DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.difference T) (radius^2)
  let offset : ℝ := ((1/6 : ℝ)-1) * radius^2
  have hrepr (s : ℝ) : targetVarianceGap edges w
      (realization T (angleLine θstar dir s)) radius varianceCoefficient =
      Energy.Analytic.CosinePolynomial.evaluate freq coeff (Energy.Analytic.CosinePolynomial.line θstar dir s) + offset := by
    have h := DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.raw_targetVariance w T hroot.weight_sum
      (angleLine θstar dir s)
    calc
      _ = Energy.Analytic.CosinePolynomial.evaluate freq coeff (angleLine θstar dir s) + offset := by
        simpa [freq, coeff, offset] using h
      _ = Energy.Analytic.CosinePolynomial.evaluate freq coeff (Energy.Analytic.CosinePolynomial.line θstar dir s) + offset := by
        rfl
  have hidentity := DiskCovering.N11.Lower.Candidate.CandidateStationarity11.root_realization_eq_of_response
    w θstar zstar hroot hresponse T (hTanchors θstar)
      (fun v hv => hTfree θstar v hv)
  have hstartZero : targetVarianceGap edges w
      (realization T (angleLine θstar dir 0)) radius varianceCoefficient = 0 := by
    rw [hstart, ← hidentity]
    exact targetVarianceGap_zero_of_contacts edges w zstar radius varianceCoefficient
      hroot.weight_sum hroot.contacts
  have hfirst : Energy.Analytic.CosinePolynomial.first freq coeff θstar dir = 0 := by
    have hP : HasDerivAt (fun s => targetVarianceGap edges w
        (realization T (angleLine θstar dir s)) radius varianceCoefficient) 0 0 := by
      exact DiskCovering.N11.Lower.Candidate.CandidateStationarity11.targetVarianceGap_stationary_on_line
        w θstar zstar hroot T hidentity dir hdir0
    have hEval := Energy.Analytic.CosinePolynomial.evaluate_line_deriv freq coeff θstar dir (0 : ℝ)
    have hEval' : HasDerivAt
        (fun s => Energy.Analytic.CosinePolynomial.evaluate freq coeff (Energy.Analytic.CosinePolynomial.line θstar dir s) + offset)
        (Energy.Analytic.CosinePolynomial.first freq coeff θstar dir) 0 := by
      simpa [Energy.Analytic.CosinePolynomial.line, offset] using hEval.add_const offset
    have hreprFun : (fun s => targetVarianceGap edges w
        (realization T (angleLine θstar dir s)) radius varianceCoefficient) =
        (fun s => Energy.Analytic.CosinePolynomial.evaluate freq coeff
          (Energy.Analytic.CosinePolynomial.line θstar dir s) + offset) := funext hrepr
    have hP' : HasDerivAt (fun s => targetVarianceGap edges w
        (realization T (angleLine θstar dir s)) radius varianceCoefficient)
        (Energy.Analytic.CosinePolynomial.first freq coeff θstar dir) 0 := by
      simpa only [← hreprFun] using hEval'
    exact (hP.unique hP').symm
  have hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Energy.Analytic.CosinePolynomial.second freq coeff (Energy.Analytic.CosinePolynomial.line θstar dir t) dir := by
    intro t ht
    have hdom := hline t ht
    have hqf := proposal_curvature_transfer w T hproposal herror
      (angleLine θstar dir t) hdom (lineDirection θstar θ)
    have hdir_eq : DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.anchorDirection (lineDirection θstar θ) = dir := by
      rfl
    rw [hdir_eq] at hqf
    have hpath : angleLine θstar dir t = Energy.Analytic.CosinePolynomial.line θstar dir t := by
      funext i
      rfl
    rw [hpath] at hqf
    exact hqf
  have hmin := Energy.Analytic.CosinePolynomial.line_minimum freq coeff θstar dir hsecond hfirst
  have hineq : targetVarianceGap edges w
      (realization T (angleLine θstar dir 0)) radius varianceCoefficient ≤
      targetVarianceGap edges w (realization T (angleLine θstar dir 1)) radius varianceCoefficient := by
    rw [hrepr 0, hrepr 1]
    simpa [Energy.Analytic.CosinePolynomial.line] using hmin
  have hfinal : 0 ≤ targetVarianceGap edges w
      (realization T (angleLine θstar dir 1)) radius varianceCoefficient := by
    linarith [hineq, hstartZero]
  rw [hend] at hfinal
  exact hfinal

/-- Construct the original continuous certificate from the three allowed
inputs. The exact weights field is the caller's same-root `w`. -/
@[no_expose] noncomputable def harmonicCertificate_of_parts
    (w : DiskCovering.N11.Lower.Candidate.Edge → ℝ) (θstar : DiskCovering.N11.Lower.Candidate.Angle)
    (zstar : DiskCovering.N11.Lower.Candidate.Node → Point)
    (hroot : DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11.RootHypotheses w θstar zstar)
    (hresponse : DiskCovering.N11.Lower.Candidate.CandidateResponse11.checkResponse11 DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual = true)
    (hproposal : DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11.ProposalDomainBounds) :
    DiskCovering.N11.Lower.Candidate.HarmonicCertificate := by
  have hw : ∀ e, 0 ≤ w e := fun e => (hroot.weight_pos e).le
  have hsum := hroot.weight_sum
  let hTexists := DiskCovering.N11.Lower.Candidate.CandidatePerturbation11.actual_hessian_error_eight w hw hsum
    hroot.weight_enclosure hroot.target_enclosure hresponse
  let T : Matrix (Fin 20) Anchor ℝ := Classical.choose hTexists
  have hTdata := Classical.choose_spec hTexists
  have hextension : ∀ θ, OrderedDomain θ → ∃ a : Node → Point,
      AnchorAgreement a θ ∧
      (∀ v, v ∉ anchorSet → balancedAt w a v) ∧
      (∀ e, length (vsub (a (edges e).1) (a (edges e).2))^2 ≤
        rodSquaredFactor * radius^2) ∧
      0 ≤ targetVarianceGap edges w a radius varianceCoefficient ∧
      0 < weightedRodLength edges w a := by
    rcases hTdata with ⟨hTanchors, hTfree, hrodError, hessianError⟩
    intro θ hθ
    refine ⟨DiskCovering.N11.Lower.Candidate.CandidateSemantics11.realization T θ, hTanchors θ,
      (fun v hv => hTfree θ v hv), ?_, ?_, ?_⟩
    · intro e
      exact actual_rods_of_parts T hproposal hrodError hroot.target_enclosure θ hθ e
    · exact targetGap_nonneg_of_parts w θstar zstar hroot hresponse hproposal T
        hTanchors hTfree hessianError θ hθ
    · exact Energy.Harmonic.weightedRodLength_pos_of_targetVarianceGap
        DiskCovering.N11.Lower.Candidate.edges w (DiskCovering.N11.Lower.Candidate.CandidateSemantics11.realization T θ) radius_positive
        (by norm_num [DiskCovering.N11.Lower.Candidate.varianceCoefficient, DiskCovering.N11.Lower.Candidate.CandidateInput.varianceCoefficient])
        hw hsum (targetGap_nonneg_of_parts w θstar zstar hroot hresponse hproposal T
          hTanchors hTfree hessianError θ hθ)
  exact ⟨w, hw, hsum, hextension⟩

theorem harmonicCertificate_of_parts_weights
    (w : DiskCovering.N11.Lower.Candidate.Edge → ℝ) (θstar : DiskCovering.N11.Lower.Candidate.Angle)
    (zstar : DiskCovering.N11.Lower.Candidate.Node → Point)
    (hroot : DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11.RootHypotheses w θstar zstar)
    (hresponse : DiskCovering.N11.Lower.Candidate.CandidateResponse11.checkResponse11 DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual = true)
    (hproposal : DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11.ProposalDomainBounds) :
    (harmonicCertificate_of_parts w θstar zstar hroot hresponse hproposal).weights = w := by
  simp [harmonicCertificate_of_parts]

theorem candidate_lower_of_parts
    (w : DiskCovering.N11.Lower.Candidate.Edge → ℝ) (θstar : DiskCovering.N11.Lower.Candidate.Angle)
    (zstar : DiskCovering.N11.Lower.Candidate.Node → Point)
    (hroot : DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11.RootHypotheses w θstar zstar)
    (hresponse : DiskCovering.N11.Lower.Candidate.CandidateResponse11.checkResponse11 DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual = true)
    (hproposal : DiskCovering.N11.Lower.Candidate.CandidateBridgeContracts11.ProposalDomainBounds) :
    DiskCovering.N11.Lower.Candidate.CandidateLowerGoal :=
  DiskCovering.N11.Lower.Candidate.candidate_lower_of_harmonic_certificate
    (harmonicCertificate_of_parts w θstar zstar hroot hresponse hproposal)

end
end DiskCovering.N11.Lower.Candidate.CandidateExtension11
