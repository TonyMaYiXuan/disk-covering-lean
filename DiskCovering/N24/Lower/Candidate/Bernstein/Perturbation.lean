module

public import DiskCovering.N24.Lower.Candidate.Bernstein.ResponseModel

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicTensorBounds DiskCovering.Energy.Harmonic.HarmonicFourier
noncomputable section

def step : ℝ := 1/10^12

def weights (p : Proposal) (e : Rod) : ℝ := p.weight e
def rows (p : Proposal) (e : Rod) (a : Anchor) : ℝ := p.dyadic e a

def modelCoefficients (p : Proposal) : Mode → ℝ :=
  Sum.elim ((4/5 : ℝ) • quadraticMoment (weights p) (rows p))
    (((1/10 : ℝ)/(p.target:ℝ)) • quarticMoment (weights p) (rows p))

private theorem numeric_moments (p : Proposal) (ok : p.check=true) :
    mass (quadraticMoment criticalWeight trueRow-quadraticMoment (weights p) (rows p)) ≤ 370*step ∧
    mass (quarticMoment criticalWeight trueRow-quarticMoment (weights p) (rows p)) ≤ 1570*step ∧
    mass (quarticMoment (weights p) (rows p)) ≤ 32 := by
  have ep : 0 ≤ step := by norm_num [step]
  have hd (e : Rod) : mass (trueRow e-rows p e) ≤ step := (model_row p ok e).1
  have hb (e : Rod) : mass (rows p e) ≤ 2 := (model_row p ok e).2
  have ht (e : Rod) : mass (trueRow e) ≤ 3 := by
    have hh := mass_le_mass_sub_add (trueRow e) (rows p e)
    linarith [hd e,hb e,show step ≤ 1 by norm_num [step]]
  have eD (e : Rod) := rod_tensor_errors (trueRow e) (rows p e) step ep (ht e) (hb e)
    (show mass (trueRow e-rows p e) ≤ 2*step by linarith [hd e])
  have eW (e : Rod) : |criticalWeight e-weights p e| ≤ step :=
    (model_weight p ok e).trans (by norm_num [step])
  have hq e : mass (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic (rows p e)) ≤ 4 := by
    rw [mass_quadratic]
    nlinarith [mul_nonneg (mass_nonneg (rows p e)) (sub_nonneg.mpr (hb e)),hb e]
  have hh e : mass (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic (rows p e)) ≤ 16 := by
    rw [mass_quartic]
    have h := pow_le_pow_left₀ (mass_nonneg (rows p e)) (hb e) 4
    norm_num at h
    exact h
  have ew := fun e => (weight_positive e).le
  have eq := weighted_error criticalWeight (weights p) (fun e => DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic (trueRow e))
    (fun e => DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic (rows p e)) step (10*step) 4 ep ew weight_sum eW (fun e => (eD e).1) hq
  have ek := weighted_error criticalWeight (weights p) (fun e => DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic (trueRow e))
    (fun e => DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic (rows p e)) step (130*step) 16 ep ew weight_sum eW (fun e => (eD e).2) hh
  have hw : mass (weights p) ≤ 2 := by
    have h0 : mass criticalWeight=1 := by simp [mass,abs_of_nonneg (ew _),weight_sum]
    have h1 : mass (weights p-criticalWeight) ≤ 90*step := by
      calc
        _ ≤ ∑ _e : Rod, step := Finset.sum_le_sum (fun e _ => by
          simpa only [Pi.sub_apply,abs_sub_comm] using eW e)
        _ = _ := by simp
    linarith [mass_le_mass_sub_add (weights p) criticalWeight,show 90*step ≤ 1 by norm_num [step]]
  refine ⟨?_,?_,?_⟩
  · norm_num [quadraticMoment] at eq ⊢
    linarith
  · norm_num [quarticMoment] at ek ⊢
    linarith
  · calc
      _ ≤ ∑ e, |weights p e| * mass (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic (rows p e)) := mass_weighted _ _
      _ ≤ ∑ e, |weights p e| * 16 :=
        Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hh e) (abs_nonneg _))
      _ = mass (weights p)*16 := by rw [←Finset.sum_mul]; rfl
      _ ≤ 32 := by linarith

theorem coefficient_error (p : Proposal) (ok : p.check=true) :
    mass (trueCoefficients criticalWeight exactResponse radius - modelCoefficients p) ≤ 5000*step := by
  obtain ⟨hQ,hK,hB⟩ := numeric_moments p ok
  obtain ⟨hr,ht,hδ⟩ := model_target p ok
  have rr : 0 < radius^2 := by linarith
  have tt : (0:ℝ) < p.target := by linarith
  let α : ℝ := (1/10)/radius^2
  let β : ℝ := (1/10)/(p.target:ℝ)
  have ea : |α| ≤ 2 := by rw [abs_of_nonneg (div_nonneg (by norm_num) rr.le)]; exact (div_le_iff₀ rr).mpr (by linarith)
  have ed : |α-β| ≤ 40*step := by
    have eq : α-β=(1/10)*((p.target:ℝ)-radius^2)/(radius^2*(p.target:ℝ)) := by
      dsimp [α,β]; field_simp [DiskCovering.N24.Root.radius_pos.ne',tt.ne']
    rw [eq,abs_div,abs_mul,abs_of_pos (mul_pos rr tt)]
    have hsq : (1/400:ℝ) ≤ radius^2*(p.target:ℝ) := by
      nlinarith [mul_le_mul hr ht (by norm_num : (0:ℝ) ≤ 1/20) rr.le]
    have hs : |(p.target:ℝ)-radius^2|≤1/10^13 := by rwa [abs_sub_comm]
    apply (div_le_iff₀ (mul_pos rr tt)).mpr
    norm_num [step] at *
    nlinarith
  let K := quarticMoment criticalWeight trueRow
  let B := quarticMoment (weights p) (rows p)
  have sep : α • K-β • B=α • (K-B)+(α-β) • B := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hk : mass (α • K-β • B) ≤ 4420*step := by
    rw [sep]
    have z := mass_add_le (α • (K-B)) ((α-β) • B)
    rw [mass_smul,mass_smul] at z
    have z₁ := mul_le_mul ea hK (mass_nonneg (K-B)) (by norm_num : (0:ℝ)≤2)
    have z₂ := mul_le_mul ed hB (mass_nonneg B) (by norm_num [step] : 0≤40*step)
    linarith
  have split : mass (trueCoefficients criticalWeight exactResponse radius-modelCoefficients p) =
      (4/5:ℝ)*mass (quadraticMoment criticalWeight trueRow-quadraticMoment (weights p) (rows p))+
      mass (α • K-β • B) := by
    unfold mass trueCoefficients modelCoefficients
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have q (x y : ℝ) : |(4/5)*x-(4/5)*y|=(4/5)*|x-y| := by rw [←mul_sub,abs_mul]; norm_num
    simp_rw [q]
    simp only [←Finset.mul_sum]
    rfl
  rw [split]
  linarith [show 0 ≤ step by norm_num [step]]

theorem actual_second_error (p : Proposal) (ok : p.check=true) (θ h : Anchor → ℝ) :
    |DiskCovering.Energy.Analytic.CosinePolynomial.second rawFrequencyReal (trueCoefficients criticalWeight exactResponse radius) θ h -
      DiskCovering.Energy.Analytic.CosinePolynomial.second rawFrequencyReal (modelCoefficients p) θ h| ≤
        (1/10000000)*∑ i, h i^2 := by
  have hz := raw_second_error (trueCoefficients criticalWeight exactResponse radius) (modelCoefficients p) θ h
  have hv : 0 ≤ ∑ i, h i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  exact hz.trans (mul_le_mul_of_nonneg_right (by linarith [coefficient_error p ok,show 16*(5000*step) ≤ 1/10000000 by norm_num [step]]) hv)

end
end DiskCovering.N24.Lower.Candidate.Bernstein
