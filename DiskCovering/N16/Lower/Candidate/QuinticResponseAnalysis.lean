module

public import DiskCovering.N16.Root.StressSemantics
public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Lower.Candidate.HarmonicExtension
public import DiskCovering.Energy.Harmonic.HarmonicCoefficientBounds
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis
open Energy.Harmonic (targetVarianceGap)



open DiskCovering.N16.Root

open scoped BigOperators Matrix

open Energy.Harmonic.HarmonicTensorBounds
open Energy.Harmonic.HarmonicFourier
open Energy.Analytic.CosinePolynomial
open DiskCovering.N16.Lower.Candidate.Extension

abbrev Edge := DiskCovering.N16.Lower.Candidate.Edge
abbrev Anchor := DiskCovering.N16.Lower.Candidate.Anchor
abbrev Node := DiskCovering.N16.Lower.Candidate.Node
abbrev RawMode := Energy.Harmonic.HarmonicFourier.RawMode 12

noncomputable def actualDifference (e : Edge) : Anchor → ℝ :=
  Energy.Harmonic.HarmonicFourier.difference DiskCovering.N16.Lower.Candidate.Input.edges
    (fullResponse actualResponse) e

noncomputable def proposalDifference (e : Edge) : Anchor → ℝ :=
  Energy.Harmonic.HarmonicFourier.difference DiskCovering.N16.Lower.Candidate.Input.edges
    (fullResponse proposalResponse) e

noncomputable def candidateRawCoefficients (w : Edge → ℝ) (D : Edge → Anchor → ℝ)
    (target : ℝ) : RawMode → ℝ :=
  Sum.elim
    ((7/10 : ℝ) • quadraticMoment w D)
    (((3/20 : ℝ) / target) • quarticMoment w D)

theorem candidateRawCoefficients_eval (w : Edge → ℝ)
    (D : Edge → Anchor → ℝ) (target : ℝ) (θ : Anchor → ℝ) :
    Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (candidateRawCoefficients w D target) θ =
      (7/10 : ℝ) *
        (∑ e, w e * Energy.Harmonic.HarmonicFourier.quadratic (D e) θ) +
      ((3/20 : ℝ) / target) *
        (∑ e, w e * Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
  have hpair :
      (∑ p : Anchor × Anchor,
        ((7/10 : ℝ) * quadraticMoment w D p) *
          Real.cos (Energy.Analytic.CosinePolynomial.phase
            (Energy.Harmonic.HarmonicFourier.rawFrequencyReal (Sum.inl p)) θ)) =
        (7/10 : ℝ) * (∑ e, w e * Energy.Harmonic.HarmonicFourier.quadratic (D e) θ) := by
    calc
      _ = (7/10 : ℝ) *
          ∑ p : Anchor × Anchor,
            Energy.Harmonic.HarmonicTensorBounds.weighted w
              (fun e => Energy.Harmonic.HarmonicTensorBounds.quadratic (D e)) p *
              Real.cos (Energy.Analytic.CosinePolynomial.phase
                (Energy.Harmonic.HarmonicFourier.rawFrequencyReal (Sum.inl p)) θ) := by
          simp only [Energy.Harmonic.HarmonicTensorBounds.quadraticMoment]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ = (7/10 : ℝ) *
          ∑ e, w e * ∑ p : Anchor × Anchor,
            Energy.Harmonic.HarmonicTensorBounds.quadratic (D e) p *
              Real.cos (Energy.Analytic.CosinePolynomial.phase
                (Energy.Harmonic.HarmonicFourier.rawFrequencyReal (Sum.inl p)) θ) := by
          rw [Energy.Harmonic.HarmonicFourier.weighted_pairing]
      _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro e _
          simp [Energy.Harmonic.HarmonicFourier.raw_phase_pair,
            Energy.Harmonic.HarmonicTensorBounds.quadratic, Energy.Harmonic.HarmonicTensorBounds.tensor,
            Energy.Harmonic.HarmonicFourier.quadratic, Fintype.sum_prod_type]
  have hquartic :
      (∑ p : (Anchor × Anchor) × (Anchor × Anchor),
        (((3/20 : ℝ) / target) * quarticMoment w D p) *
          Real.cos (Energy.Analytic.CosinePolynomial.phase
            (Energy.Harmonic.HarmonicFourier.rawFrequencyReal (Sum.inr p)) θ)) =
        ((3/20 : ℝ) / target) *
          (∑ e, w e * Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
    have hinner (e : Edge) :
        (∑ p : (Anchor × Anchor) × (Anchor × Anchor),
          Energy.Harmonic.HarmonicTensorBounds.quartic (D e) p *
            Real.cos (Energy.Analytic.CosinePolynomial.phase
              (Energy.Harmonic.HarmonicFourier.rawFrequencyReal (Sum.inr p)) θ)) =
          Energy.Harmonic.HarmonicFourier.quartic (D e) θ := by
      simp only [Energy.Harmonic.HarmonicFourier.raw_phase_fourth,
        Energy.Harmonic.HarmonicTensorBounds.quartic, Energy.Harmonic.HarmonicTensorBounds.quadratic,
        Energy.Harmonic.HarmonicTensorBounds.tensor, Energy.Harmonic.HarmonicFourier.quartic,
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    calc
      _ = ((3/20 : ℝ) / target) *
          ∑ p : (Anchor × Anchor) × (Anchor × Anchor),
            Energy.Harmonic.HarmonicTensorBounds.weighted w
              (fun e => Energy.Harmonic.HarmonicTensorBounds.quartic (D e)) p *
              Real.cos (Energy.Analytic.CosinePolynomial.phase
                (Energy.Harmonic.HarmonicFourier.rawFrequencyReal (Sum.inr p)) θ) := by
          simp only [Energy.Harmonic.HarmonicTensorBounds.quarticMoment]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ = ((3/20 : ℝ) / target) *
          ∑ e, w e * ∑ p : (Anchor × Anchor) × (Anchor × Anchor),
            Energy.Harmonic.HarmonicTensorBounds.quartic (D e) p *
              Real.cos (Energy.Analytic.CosinePolynomial.phase
                (Energy.Harmonic.HarmonicFourier.rawFrequencyReal (Sum.inr p)) θ) := by
          rw [Energy.Harmonic.HarmonicFourier.weighted_pairing]
      _ = _ := by
          apply congrArg (fun z : ℝ => ((3/20 : ℝ) / target) * z)
          apply Finset.sum_congr rfl
          intro e _
          rw [hinner e]
  unfold Energy.Analytic.CosinePolynomial.evaluate candidateRawCoefficients
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  exact congrArg₂ (· + ·) hpair hquartic

theorem targetVarianceGap_rawRepresentation
    (w : Edge → ℝ) (T : Node → Anchor → ℝ) (θ : Anchor → ℝ) (r : ℝ)
    (hr : r ≠ 0) (hsum : ∑ e, w e = 1) :
    targetVarianceGap DiskCovering.N16.Lower.Candidate.Input.edges w
        (Energy.Harmonic.HarmonicFourier.realization T θ) r (3/20 : ℝ) =
      Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (candidateRawCoefficients w
          (Energy.Harmonic.HarmonicFourier.difference DiskCovering.N16.Lower.Candidate.Input.edges T) (r^2)) θ +
        ((3/20 : ℝ)-1)*r^2 := by
  rw [Energy.Harmonic.HarmonicFourier.targetVariance_expansion DiskCovering.N16.Lower.Candidate.Input.edges w T θ r
    (3/20 : ℝ) hr hsum]
  rw [candidateRawCoefficients_eval]
  norm_num

private theorem fullResponse_mass_le_one (T : Matrix (Fin 26) Anchor ℝ)
    (hT : Exact.Matrix.HarmonicResponse.rowNorm T ≤ 1) (v : Node) :
    mass (fullResponse T v) ≤ 1 := by
  refine Fin.addCases (m := 12) (n := 26) (fun i => ?_) (fun i => ?_) v
  · have hfull : fullResponse T (Fin.castAdd 26 i) =
        fun j : Anchor => if i = j then 1 else 0 := by
      funext j
      simp [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse]
    rw [hfull]
    change (∑ j : Anchor, |if i = j then (1:ℝ) else 0|) ≤ 1
    calc
      _ = ∑ j : Anchor, (if i = j then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = 1 := by simp
      _ ≤ 1 := le_rfl
  · have hfull : fullResponse T (Fin.natAdd 12 i) = T i := by
      funext j
      simp [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse]
    rw [hfull]
    have h := Exact.Matrix.HarmonicResponse.row_sum_le T i
    simpa [mass] using h.trans hT

private theorem fullResponse_error_mass (T Tbar : Matrix (Fin 26) Anchor ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hT : Exact.Matrix.HarmonicResponse.rowNorm (T - Tbar) ≤ ε) (v : Node) :
    mass (fullResponse T v - fullResponse Tbar v) ≤ ε := by
  refine Fin.addCases (m := 12) (n := 26) (fun i => ?_) (fun i => ?_) v
  · have hfull : fullResponse T (Fin.castAdd 26 i) -
        fullResponse Tbar (Fin.castAdd 26 i) = 0 := by
      funext j
      simp [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse]
    rw [hfull]
    unfold mass
    simp
    exact hε
  · have hfull : fullResponse T (Fin.natAdd 12 i) -
        fullResponse Tbar (Fin.natAdd 12 i) = T i - Tbar i := by
      funext j
      simp [fullResponse, Energy.Harmonic.DirichletResponse.fullResponse]
    rw [hfull]
    have h := Exact.Matrix.HarmonicResponse.row_sum_le (T - Tbar) i
    simpa [mass] using h.trans hT

private theorem actual_difference_error (root : RootFiniteFacts) (e : Edge) :
    mass (actualDifference e - proposalDifference e) ≤ 2*(1/10^20 : ℝ) := by
  have hresp := actual_response_bounds root |>.2
  have hsrc := fullResponse_error_mass actualResponse proposalResponse
    (by norm_num) hresp (DiskCovering.N16.Lower.Candidate.Input.edges e).1
  have htgt := fullResponse_error_mass actualResponse proposalResponse
    (by norm_num) hresp (DiskCovering.N16.Lower.Candidate.Input.edges e).2
  have hid : actualDifference e - proposalDifference e =
      (fullResponse actualResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).1 -
        fullResponse proposalResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).1) -
      (fullResponse actualResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).2 -
        fullResponse proposalResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).2) := by
    funext i
    simp only [actualDifference, proposalDifference, Energy.Harmonic.HarmonicFourier.difference,
      Pi.sub_apply]
    ring
  rw [hid]
  calc
    _ ≤ mass (fullResponse actualResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).1 -
          fullResponse proposalResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).1) +
        mass (fullResponse actualResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).2 -
          fullResponse proposalResponse (DiskCovering.N16.Lower.Candidate.Input.edges e).2) := mass_sub_le _ _
    _ ≤ 2*(1/10^20 : ℝ) := by linarith

private theorem proposal_difference_mass (e : Edge) :
    mass (proposalDifference e) ≤ 2 := by
  have hrow := DiskCovering.N16.Lower.Candidate.ResponseBounds.response_bound
  have hsrc := fullResponse_mass_le_one proposalResponse hrow
    (DiskCovering.N16.Lower.Candidate.Input.edges e).1
  have htgt := fullResponse_mass_le_one proposalResponse hrow
    (DiskCovering.N16.Lower.Candidate.Input.edges e).2
  exact (mass_sub_le _ _).trans (by linarith)

private theorem actual_difference_mass (root : RootFiniteFacts) (e : Edge) :
    mass (actualDifference e) ≤ 3 := by
  have h := mass_le_mass_sub_add (actualDifference e) (proposalDifference e)
  have hd := actual_difference_error root e
  have hb := proposal_difference_mass e
  have hε : (0 : ℝ) ≤ (1/10^20 : ℝ) := by norm_num
  have hsmall : 2*(1/10^20 : ℝ) ≤ 1 := by norm_num
  nlinarith

private theorem weighted_moment_errors54
    (w wbar : Edge → ℝ) (D Dbar : Edge → Anchor → ℝ)
    (ε η : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1/54)
    (hη : 0 ≤ η) (hηsmall : η ≤ ε/2)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ η)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε) :
    mass (quadraticMoment w D-quadraticMoment wbar Dbar) ≤ 190*ε ∧
    mass (quarticMoment w D-quarticMoment wbar Dbar) ≤ 850*ε ∧
    mass (quarticMoment wbar Dbar) ≤ 32 := by
  have he e := Energy.Harmonic.HarmonicTensorBounds.rod_tensor_errors (D e) (Dbar e) ε hε
    (hD e) (hbar e) (hdiff e)
  have hq e : mass (Energy.Harmonic.HarmonicTensorBounds.quadratic (Dbar e)) ≤ 4 := by
    rw [Energy.Harmonic.HarmonicTensorBounds.mass_quadratic]
    have hb := hbar e
    have h0 := mass_nonneg (Dbar e)
    nlinarith
  have hk e : mass (Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e)) ≤ 16 := by
    rw [Energy.Harmonic.HarmonicTensorBounds.mass_quartic]
    have hm := pow_le_pow_left₀ (mass_nonneg (Dbar e)) (hbar e) 4
    norm_num at hm
    exact hm
  have hwbar : mass wbar ≤ 2 := by
    have hwMass : mass w = 1 := by
      calc
        mass w = ∑ e, w e := by
          unfold mass
          simp_rw [abs_of_nonneg (hw _)]
        _ = 1 := hsum
    have hdiffW : mass (wbar-w) ≤ 54*η := by
      unfold mass
      calc
        _ ≤ ∑ _e : Edge, η := Finset.sum_le_sum (fun e _ => by
          simpa only [Pi.sub_apply, abs_sub_comm] using hdw e)
        _ = 54*η := by simp
    have hm := mass_le_mass_sub_add wbar w
    nlinarith
  have hQ := Energy.Harmonic.HarmonicTensorBounds.weighted_error w wbar
    (fun e => Energy.Harmonic.HarmonicTensorBounds.quadratic (D e))
    (fun e => Energy.Harmonic.HarmonicTensorBounds.quadratic (Dbar e))
    η (10*ε) 4 hη hw hsum hdw (fun e => (he e).1) hq
  have hK := Energy.Harmonic.HarmonicTensorBounds.weighted_error w wbar
    (fun e => Energy.Harmonic.HarmonicTensorBounds.quartic (D e))
    (fun e => Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e))
    η (130*ε) 16 hη hw hsum hdw (fun e => (he e).2) hk
  have hcard : (Fintype.card Edge : ℝ) = 54 := by norm_num
  rw [hcard] at hQ hK
  refine ⟨?_, ?_, ?_⟩
  · change mass (quadraticMoment w D-quadraticMoment wbar Dbar) ≤ _ at hQ
    calc
      _ ≤ 10*ε + 54*η*4 := hQ
      _ ≤ 190*ε := by nlinarith [hεsmall, hηsmall]
  · change mass (quarticMoment w D-quarticMoment wbar Dbar) ≤ _ at hK
    calc
      _ ≤ 130*ε + 54*η*16 := hK
      _ ≤ 850*ε := by nlinarith [hεsmall, hηsmall]
  · calc
      _ ≤ ∑ e, |wbar e| * mass (Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e)) := mass_weighted _ _
      _ ≤ ∑ e, |wbar e| * 16 := Finset.sum_le_sum
        (fun e _ => mul_le_mul_of_nonneg_left (hk e) (abs_nonneg _))
      _ = mass wbar * 16 := by rw [← Finset.sum_mul]; rfl
      _ ≤ 32 := by nlinarith [hwbar]

theorem actualRawCoefficient_error (root : RootFiniteFacts) (balance : RootBalanceFacts) :
    mass (candidateRawCoefficients Root.StressModel.weights actualDifference (radius^2) -
      candidateRawCoefficients proposalWeights proposalDifference
        (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) ≤ (3000 : ℝ) / 10^20 := by
  let ε : ℝ := 1/10^20
  let target : ℝ := (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)
  have hw (e : Edge) : 0 ≤ Root.StressModel.weights e :=
    (root_weights_positive_of_facts root e).le
  have hsum : ∑ e, Root.StressModel.weights e = 1 :=
    root_weight_sum_of_multiplier_sum balance.multiplier_sum
  have hdw (e : Edge) :
      |Root.StressModel.weights e - proposalWeights e| ≤ (DiskCovering.N16.Lower.Candidate.Input.weightDelta : ℝ) := by
    have h := root.weight_enclosure e
    simpa [proposalWeights] using h
  have hD (e : Edge) : mass (actualDifference e) ≤ 3 :=
    actual_difference_mass root e
  have hbar (e : Edge) : mass (proposalDifference e) ≤ 2 :=
    proposal_difference_mass e
  have hdiff (e : Edge) : mass (actualDifference e-proposalDifference e) ≤ 2*ε := by
    simpa [ε] using actual_difference_error root e
  have hmoment := weighted_moment_errors54
    (w := Root.StressModel.weights) (wbar := proposalWeights)
    (D := actualDifference) (Dbar := proposalDifference)
    (ε := ε) (η := (DiskCovering.N16.Lower.Candidate.Input.weightDelta : ℝ))
    (by norm_num [ε]) (by norm_num [ε]) (by norm_num [DiskCovering.N16.Lower.Candidate.Input.weightDelta])
    (by norm_num [ε, DiskCovering.N16.Lower.Candidate.Input.weightDelta])
    hw hsum hdw hD hbar hdiff
  rcases hmoment with ⟨hQ, hK, hKbar⟩
  have htgtStrong : (94/1000 : ℝ) ≤ target := by
    norm_num [target, DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared]
  have htgt : (9/100 : ℝ) ≤ target := by linarith [htgtStrong]
  have hr2 : (9/100 : ℝ) ≤ radius^2 := by
    have h := (abs_le.mp root.target_enclosure).1
    have htgt' : (94/1000 : ℝ) ≤ (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) := by
      simpa [target] using htgtStrong
    norm_num [DiskCovering.N16.Lower.Candidate.Input.targetDelta] at h
    linarith
  let α : ℝ := (3/20 : ℝ)/radius^2
  let β : ℝ := (3/20 : ℝ)/target
  have hα : |α| ≤ 5/3 := by
    have hr : 0 < radius^2 := by linarith
    rw [abs_of_nonneg (div_nonneg (by norm_num) hr.le)]
    apply (div_le_iff₀ hr).2
    norm_num
    nlinarith [hr2]
  have hαβ : |α - β| ≤ 20 * (DiskCovering.N16.Lower.Candidate.Input.targetDelta : ℝ) := by
    have hr : 0 < radius^2 := by linarith
    have ht : 0 < target := by linarith
    have hid0 : (3/20 : ℝ)/radius^2 - (3/20 : ℝ)/target =
        (3/20 : ℝ) * (target-radius^2) / (radius^2*target) := by
      field_simp [hr.ne', ht.ne']
      have hcancel : radius^2 * (radius^2)⁻¹ = 1 :=
        mul_inv_cancel₀ hr.ne'
      simp only [div_eq_mul_inv]
      nlinarith [hcancel]
    have hid : α-β = (3/20 : ℝ) * (target-radius^2) /
        (radius^2*target) := by simpa [α, β] using hid0
    rw [hid, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/20 : ℝ)),
      abs_of_pos (mul_pos hr ht)]
    have htargetErr : |target-radius^2| ≤ (DiskCovering.N16.Lower.Candidate.Input.targetDelta : ℝ) := by
      simpa [target, abs_sub_comm] using root.target_enclosure
    have hden : (9/100:ℝ)^2 ≤ radius^2*target := by
      have hm := mul_le_mul hr2 htgt
        (by norm_num : (0:ℝ) ≤ (9/100:ℝ)) (by linarith [htgt])
      nlinarith
    have hbound : (3/20:ℝ)*|target-radius^2| ≤
        (3/20:ℝ)*(DiskCovering.N16.Lower.Candidate.Input.targetDelta:ℝ) :=
      mul_le_mul_of_nonneg_left htargetErr (by norm_num)
    have hratio : ((3/20:ℝ)*|target-radius^2|)/(radius^2*target) ≤
        ((3/20:ℝ)*(DiskCovering.N16.Lower.Candidate.Input.targetDelta:ℝ))/(9/100:ℝ)^2 := by
      apply (div_le_iff₀ (mul_pos hr ht)).2
      have hden' := hden
      norm_num [DiskCovering.N16.Lower.Candidate.Input.targetDelta] at hbound ⊢
      nlinarith
    have hnum : ((3/20:ℝ)*(DiskCovering.N16.Lower.Candidate.Input.targetDelta:ℝ))/(9/100:ℝ)^2 ≤
        20*(DiskCovering.N16.Lower.Candidate.Input.targetDelta:ℝ) := by
      norm_num [DiskCovering.N16.Lower.Candidate.Input.targetDelta]
    exact hratio.trans hnum
  have hquartic : mass (α • quarticMoment Root.StressModel.weights actualDifference -
      β • quarticMoment proposalWeights proposalDifference) ≤
      |α| * (850*ε) + |α - β| * 32 := by
    have hdecomp : α • quarticMoment Root.StressModel.weights actualDifference -
        β • quarticMoment proposalWeights proposalDifference =
        α • (quarticMoment Root.StressModel.weights actualDifference -
          quarticMoment proposalWeights proposalDifference) +
        (α-β) • quarticMoment proposalWeights proposalDifference := by
      funext p
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    calc
      _ ≤ mass (α • (quarticMoment Root.StressModel.weights actualDifference -
            quarticMoment proposalWeights proposalDifference)) +
          mass ((α-β) • quarticMoment proposalWeights proposalDifference) := mass_add_le _ _
      _ = |α| * mass (quarticMoment Root.StressModel.weights actualDifference -
            quarticMoment proposalWeights proposalDifference) +
          |α - β| * mass (quarticMoment proposalWeights proposalDifference) := by
            rw [mass_smul, mass_smul]
      _ ≤ |α| * (850*ε) + |α - β| * 32 := by
            exact add_le_add (mul_le_mul_of_nonneg_left hK (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hKbar (abs_nonneg _))
  have hpair : mass ((7 / 10 : ℝ) •
      (quadraticMoment Root.StressModel.weights actualDifference -
        quadraticMoment proposalWeights proposalDifference)) ≤
      (7 / 10 : ℝ) * (190*ε) := by
    rw [mass_smul, abs_of_nonneg (by norm_num : (0:ℝ)≤7/10)]
    exact mul_le_mul_of_nonneg_left hQ (by norm_num)
  have hdecomp : candidateRawCoefficients Root.StressModel.weights actualDifference (radius^2) -
      candidateRawCoefficients proposalWeights proposalDifference target =
      Sum.elim
        ((7 / 10 : ℝ) • (quadraticMoment Root.StressModel.weights actualDifference -
          quadraticMoment proposalWeights proposalDifference))
        (α • quarticMoment Root.StressModel.weights actualDifference -
          β • quarticMoment proposalWeights proposalDifference) := by
    funext m
    cases m with
    | inl p => simp [candidateRawCoefficients, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    | inr p => simp [candidateRawCoefficients, α, β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdecomp]
  have hmassSplit : mass (Sum.elim
      ((7 / 10 : ℝ) • (quadraticMoment Root.StressModel.weights actualDifference -
        quadraticMoment proposalWeights proposalDifference))
      (α • quarticMoment Root.StressModel.weights actualDifference -
        β • quarticMoment proposalWeights proposalDifference)) =
      mass ((7 / 10 : ℝ) • (quadraticMoment Root.StressModel.weights actualDifference -
        quadraticMoment proposalWeights proposalDifference)) +
      mass (α • quarticMoment Root.StressModel.weights actualDifference -
        β • quarticMoment proposalWeights proposalDifference) := by
    simp [mass, Fintype.sum_sum_type]
  rw [hmassSplit]
  have hfinal : (7 / 10 : ℝ) * (190*ε) + |α| * (850*ε) + (|α - β|) * (32 : ℝ) ≤
      (3000 : ℝ)/(10^20 : ℝ) := by
    rw [show ε=(1/10^20:ℝ) by rfl]
    have hdel : (DiskCovering.N16.Lower.Candidate.Input.targetDelta:ℝ)=1/10^35 := by norm_num [DiskCovering.N16.Lower.Candidate.Input.targetDelta]
    rw [hdel] at hαβ
    norm_num at hαβ
    have hα' : |α| ≤ 2 := hα.trans (by norm_num)
    nlinarith
  have hfinal' : (7/10:ℝ)*(190*ε) +
      (|α| * (850*ε) + (|α - β|) * (32:ℝ)) ≤ (3000:ℝ)/(10^20:ℝ) := by
    simpa [add_assoc] using hfinal
  exact (add_le_add hpair hquartic).trans hfinal'

theorem actualRawSecond_error (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (θ h : Anchor → ℝ) :
    |Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (candidateRawCoefficients Root.StressModel.weights actualDifference (radius^2)) θ h -
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (candidateRawCoefficients proposalWeights proposalDifference
          (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) θ h| ≤
      (1/10^14 : ℝ) * ∑ i, h i^2 := by
  have hraw := Energy.Harmonic.HarmonicFourier.raw_second_error
    (candidateRawCoefficients Root.StressModel.weights actualDifference (radius^2))
    (candidateRawCoefficients proposalWeights proposalDifference
      (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) θ h
  have hcoef := actualRawCoefficient_error root balance
  have hsum : 0 ≤ ∑ i, h i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (h i))
  have hcoef' : 16 * mass
      (candidateRawCoefficients Root.StressModel.weights actualDifference (radius^2) -
        candidateRawCoefficients proposalWeights proposalDifference
          (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) ≤ (1/10^14 : ℝ) := by
    norm_num at hcoef ⊢
    nlinarith
  calc
    _ ≤ 16 * mass
        (candidateRawCoefficients Root.StressModel.weights actualDifference (radius^2) -
          candidateRawCoefficients proposalWeights proposalDifference
            (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) * ∑ i, h i^2 := hraw
    _ ≤ (1/10^14 : ℝ) * ∑ i, h i^2 :=
      mul_le_mul_of_nonneg_right hcoef' hsum

/-- The original angle domain fixes anchor zero. Its eleven free directions
must retain the exact norm when applying the twelve-coordinate error bound. -/
def anchoredDirection (h : Fin 11 → ℝ) : Anchor → ℝ := Fin.cases 0 h

theorem anchoredDirection_sq_sum (h : Fin 11 → ℝ) :
    (∑ i : Anchor, anchoredDirection h i ^ 2) = ∑ d : Fin 11, h d ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp [anchoredDirection]

theorem anchoredDirection_eq_of_zero (h : Anchor → ℝ) (hz : h 0 = 0) :
    anchoredDirection (fun d => h d.succ) = h := by
  funext i
  refine Fin.cases ?_ (fun d => ?_) i
  · exact hz.symm
  · rfl

theorem actualRawSecond_error_anchored (root : RootFiniteFacts) (balance : RootBalanceFacts)
    (θ : Anchor → ℝ) (h : Fin 11 → ℝ) :
    |Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (candidateRawCoefficients Root.StressModel.weights actualDifference (radius^2))
          θ (anchoredDirection h) -
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal
        (candidateRawCoefficients proposalWeights proposalDifference
          (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ)) θ (anchoredDirection h)| ≤
      (1/10^14 : ℝ) * ∑ d, h d^2 := by
  simpa only [anchoredDirection_sq_sum] using
    actualRawSecond_error root balance θ (anchoredDirection h)

/-- A uniform rod-square response error, reusable by the independent scalar
task without exposing or reproving the private response-row estimates. -/
theorem actualRodSquared_error (root : RootFiniteFacts) (θ : Anchor → ℝ) (e : Edge) :
    |sqDist (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
        (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).2) -
      Energy.Harmonic.HarmonicFourier.quadratic (proposalDifference e) θ| ≤ 10*(1/10^20 : ℝ) := by
  have hcoeff := (rod_tensor_errors (actualDifference e) (proposalDifference e)
    (1/10^20 : ℝ) (by norm_num) (actual_difference_mass root e)
    (proposal_difference_mass e) (actual_difference_error root e)).1
  have hpair := pairing_bound
    (Energy.Harmonic.HarmonicTensorBounds.quadratic (actualDifference e) -
      Energy.Harmonic.HarmonicTensorBounds.quadratic (proposalDifference e))
    (fun p : Anchor × Anchor => Real.cos (θ p.1 - θ p.2)) 1
    (fun p => Real.abs_cos_le_one _)
  have hdiff : Energy.Harmonic.HarmonicFourier.quadratic (actualDifference e) θ -
      Energy.Harmonic.HarmonicFourier.quadratic (proposalDifference e) θ =
      ∑ p : Anchor × Anchor,
        (Energy.Harmonic.HarmonicTensorBounds.quadratic (actualDifference e) -
          Energy.Harmonic.HarmonicTensorBounds.quadratic (proposalDifference e)) p *
          Real.cos (θ p.1 - θ p.2) := by
    simp only [Energy.Harmonic.HarmonicFourier.quadratic, Energy.Harmonic.HarmonicTensorBounds.quadratic,
      Energy.Harmonic.HarmonicTensorBounds.tensor, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have hrod : sqDist (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
      (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).2) =
      Energy.Harmonic.HarmonicFourier.quadratic (actualDifference e) θ :=
    Energy.Harmonic.HarmonicFourier.rod_quadratic DiskCovering.N16.Lower.Candidate.Input.edges (fullResponse actualResponse) θ e
  rw [hrod, hdiff]
  exact hpair.trans (by simpa only [mul_one] using hcoeff)

end DiskCovering.N16.Lower.Candidate.QuinticResponseAnalysis
