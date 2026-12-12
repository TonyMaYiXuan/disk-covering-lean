module

public import DiskCovering.N29.Lower.Candidate.FlowRootResponse
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial

@[expose] public section

/-! Exact angular Hessian of the physical harmonic potential, with one variance
coefficient per rod. All proposed rows are those used in the seven-matrix replay. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Energy.Graph (weightedEnergy)
open Geometry.Basic (length_sq)
open scoped BigOperators
open DiskCovering.N29.Lower.Candidate.FlowVariance
noncomputable section

abbrev Mode := Energy.Harmonic.HarmonicFourier.RawMode 17
abbrev V := Anchor → ℝ
def quadraticSample (D : Edge → V) (e : Edge) :=
  (1-2*c e) • Energy.Harmonic.HarmonicTensorBounds.quadratic (D e)
def quarticSample (D : Edge → V) (s : ℝ) (e : Edge) :=
  (c e/s) • Energy.Harmonic.HarmonicTensorBounds.quartic (D e)
def coefficient (w : Edge → ℝ) (D : Edge → V) (s : ℝ) : Mode → ℝ :=
  Sum.elim (Energy.Harmonic.HarmonicTensorBounds.weighted w (quadraticSample D)) (Energy.Harmonic.HarmonicTensorBounds.weighted w (quarticSample D s))
def trueCoeff : Mode → ℝ := coefficient mass trueDiff (radius^2)
def roundedCoeff : Mode → ℝ := coefficient wbar roundedDiff roundedRadiusSq
def angularConstant := (∑ e : Edge, mass e*c e)*radius^2-radius^2

theorem expansion (w : Edge → ℝ) (D : Edge → V) (s : ℝ) (θ : V) :
    Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal (coefficient w D s) θ =
      (∑ e, w e*((1-2*c e)*Energy.Harmonic.HarmonicFourier.quadratic (D e) θ)) +
      ∑ e, w e*((c e/s)*Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
  unfold Energy.Analytic.CosinePolynomial.evaluate
  rw [Fintype.sum_sum_type]
  simp only [coefficient,Sum.elim_inl,Sum.elim_inr,Energy.Harmonic.HarmonicFourier.raw_phase_pair,Energy.Harmonic.HarmonicFourier.raw_phase_fourth]
  rw [Energy.Harmonic.HarmonicFourier.weighted_pairing,Energy.Harmonic.HarmonicFourier.weighted_pairing]
  apply congrArg₂ (fun a b : ℝ => a+b)
  · apply Finset.sum_congr rfl
    intro e _
    apply congrArg (fun a : ℝ => w e*a)
    simp only [quadraticSample,Pi.smul_apply,smul_eq_mul,Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.tensor,
      Energy.Harmonic.HarmonicFourier.quadratic,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  · apply Finset.sum_congr rfl
    intro e _
    apply congrArg (fun a : ℝ => w e*a)
    simp only [quarticSample,Pi.smul_apply,smul_eq_mul,Energy.Harmonic.HarmonicTensorBounds.quartic,Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.tensor,
      Energy.Harmonic.HarmonicFourier.quartic,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem actual_potential (θ : V) :
    potential mass (physicalHarmonic θ) radius =
      Energy.Analytic.CosinePolynomial.evaluate Energy.Harmonic.HarmonicFourier.rawFrequencyReal trueCoeff θ + angularConstant := by
  have hdist e : sqDist (physicalHarmonic θ (edge e).1) (physicalHarmonic θ (edge e).2) =
      Energy.Harmonic.HarmonicFourier.quadratic (trueDiff e) θ := Energy.Harmonic.HarmonicFourier.rod_quadratic edge trueFull θ e
  have hlen e : rodLength (physicalHarmonic θ) e ^ 2 = Energy.Harmonic.HarmonicFourier.quadratic (trueDiff e) θ :=
    (length_sq _).trans (hdist e)
  have hquart e : Energy.Harmonic.HarmonicFourier.quartic (trueDiff e) θ = (Energy.Harmonic.HarmonicFourier.quadratic (trueDiff e) θ)^2 :=
    (Energy.Harmonic.HarmonicFourier.quadratic_sq (trueDiff e) θ).symm
  have hr : radius ≠ 0 := radius_pos_lt_cap.1.ne'
  rw [trueCoeff,expansion]
  unfold potential weightedEnergy angularConstant
  simp_rw [hdist,hlen,hquart]
  rw [Finset.sum_mul]
  have hlocal (e : Edge) : mass e*(c e/radius^2*((Energy.Harmonic.HarmonicFourier.quadratic (trueDiff e) θ)-radius^2)^2) =
      mass e*((1-2*c e)*Energy.Harmonic.HarmonicFourier.quadratic (trueDiff e) θ) +
      mass e*(c e/radius^2*(Energy.Harmonic.HarmonicFourier.quadratic (trueDiff e) θ)^2) +
      (mass e*c e)*radius^2 - mass e*Energy.Harmonic.HarmonicFourier.quadratic (trueDiff e) θ := by
    field_simp [hr]; ring
  simp_rw [hlocal,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem physical_second (θ h : V) (t : ℝ) :
    deriv (deriv (fun u => potential mass (physicalHarmonic (Energy.Analytic.CosinePolynomial.line θ h u)) radius)) t =
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal trueCoeff (Energy.Analytic.CosinePolynomial.line θ h t) h := by
  have hf (u : ℝ) : deriv (fun t => potential mass (physicalHarmonic (Energy.Analytic.CosinePolynomial.line θ h t)) radius) u =
      Energy.Analytic.CosinePolynomial.first Energy.Harmonic.HarmonicFourier.rawFrequencyReal trueCoeff (Energy.Analytic.CosinePolynomial.line θ h u) h := by
    simp only [actual_potential]
    exact ((Energy.Analytic.CosinePolynomial.evaluate_line_deriv _ _ _ _ u).add_const angularConstant).deriv
  rw [show deriv (fun u => potential mass (physicalHarmonic (Energy.Analytic.CosinePolynomial.line θ h u)) radius) =
      (fun u => Energy.Analytic.CosinePolynomial.first Energy.Harmonic.HarmonicFourier.rawFrequencyReal trueCoeff (Energy.Analytic.CosinePolynomial.line θ h u) h)
      from funext hf]
  exact (Energy.Analytic.CosinePolynomial.first_line_deriv _ _ _ _ _).deriv

private theorem row_norm (v : Node) : Energy.Harmonic.HarmonicTensorBounds.mass (roundedFull v) ≤ 1 := by
  by_cases h : v.val < 53
  · let i : Free := ⟨v.val,h⟩
    have hv : reorder v = Fin.natAdd 17 i := by apply Fin.ext; simp [reorder,h,i]
    simpa only [Energy.Harmonic.HarmonicTensorBounds.mass,roundedFull,hv,Energy.Harmonic.DirichletResponse.fullResponse,Fin.addCases_right] using
      (Exact.Matrix.HarmonicResponse.row_sum_le Tbar i).trans rounded_norm
  · let i : Anchor := ⟨v.val-53,by omega⟩
    have hv : reorder v = Fin.castAdd 53 i := by apply Fin.ext; simp [reorder,h,i]
    simp [Energy.Harmonic.HarmonicTensorBounds.mass,roundedFull,hv,Energy.Harmonic.DirichletResponse.fullResponse,apply_ite]

private theorem difference_bounds (e : Edge) :
    Energy.Harmonic.HarmonicTensorBounds.mass (roundedDiff e) ≤ 2 ∧ Energy.Harmonic.HarmonicTensorBounds.mass (trueDiff e) ≤ 3 ∧
    Energy.Harmonic.HarmonicTensorBounds.mass (trueDiff e-roundedDiff e) ≤ 2/10^12 := by
  have hb := (Energy.Harmonic.HarmonicTensorBounds.mass_sub_le (roundedFull (edge e).1) (roundedFull (edge e).2)).trans
    (add_le_add (row_norm _) (row_norm _))
  change Energy.Harmonic.HarmonicTensorBounds.mass (roundedDiff e) ≤ 1+1 at hb
  have hd := rod_response_error e
  change Energy.Harmonic.HarmonicTensorBounds.mass (trueDiff e-roundedDiff e) ≤ 2*(respError:ℝ) at hd
  norm_num [respError] at hd
  have ht := Energy.Harmonic.HarmonicTensorBounds.mass_le_mass_sub_add (trueDiff e) (roundedDiff e)
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem tensor_bounds (e : Edge) :
    Energy.Harmonic.HarmonicTensorBounds.mass (Energy.Harmonic.HarmonicTensorBounds.quadratic (trueDiff e)-Energy.Harmonic.HarmonicTensorBounds.quadratic (roundedDiff e)) ≤ 10/10^12 ∧
    Energy.Harmonic.HarmonicTensorBounds.mass (Energy.Harmonic.HarmonicTensorBounds.quartic (trueDiff e)-Energy.Harmonic.HarmonicTensorBounds.quartic (roundedDiff e)) ≤ 130/10^12 ∧
    Energy.Harmonic.HarmonicTensorBounds.mass (Energy.Harmonic.HarmonicTensorBounds.quadratic (roundedDiff e)) ≤ 4 ∧ Energy.Harmonic.HarmonicTensorBounds.mass (Energy.Harmonic.HarmonicTensorBounds.quartic (roundedDiff e)) ≤ 16 := by
  obtain ⟨b,t,d⟩ := difference_bounds e
  have n := Energy.Harmonic.HarmonicTensorBounds.mass_nonneg (roundedDiff e)
  have m := Energy.Harmonic.HarmonicTensorBounds.mass_nonneg (trueDiff e)
  have nt := Energy.Harmonic.HarmonicTensorBounds.mass_nonneg (trueDiff e-roundedDiff e)
  have sumB : Energy.Harmonic.HarmonicTensorBounds.mass (trueDiff e)+Energy.Harmonic.HarmonicTensorBounds.mass (roundedDiff e) ≤ 5 := by linarith
  have sumQ : (Energy.Harmonic.HarmonicTensorBounds.mass (trueDiff e))^2+(Energy.Harmonic.HarmonicTensorBounds.mass (roundedDiff e))^2 ≤ 13 := by
    nlinarith only [pow_le_pow_left₀ m t 2,pow_le_pow_left₀ n b 2]
  have hq := (Energy.Harmonic.HarmonicTensorBounds.quadratic_error (trueDiff e) (roundedDiff e)).trans
    (mul_le_mul sumB d nt (by norm_num))
  have hk := (Energy.Harmonic.HarmonicTensorBounds.quartic_error (trueDiff e) (roundedDiff e)).trans
    (mul_le_mul (mul_le_mul sumQ sumB (add_nonneg m n) (by norm_num)) d nt (by norm_num))
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [Energy.Harmonic.HarmonicTensorBounds.mass_quadratic]
    exact (pow_le_pow_left₀ n b 2).trans (by norm_num)
  · rw [Energy.Harmonic.HarmonicTensorBounds.mass_quartic]
    exact (pow_le_pow_left₀ n b 4).trans (by norm_num)

private theorem scalar_bounds (e : Edge) : |1-2*c e| ≤ 1 ∧
    |c e/radius^2| ≤ 5 ∧ |c e/(roundedRadiusSq:ℝ)| ≤ 5 ∧
    |c e/radius^2-c e/(roundedRadiusSq:ℝ)| ≤ 125/10^18 := by
  obtain ⟨hl,hu⟩ := coefficient_bounds e
  obtain ⟨hs,hr,hb⟩ := radius_close
  have hp : 0 < radius^2 := by linarith
  have hb' : 0 < (roundedRadiusSq:ℝ) := by linarith
  have hc : 0 ≤ c e := by linarith
  have prod : 1/625 ≤ radius^2*(roundedRadiusSq:ℝ) := by
    nlinarith only [mul_le_mul hr hb (by norm_num : (0:ℝ) ≤ 1/25) hp.le]
  have hid : c e/radius^2-c e/(roundedRadiusSq:ℝ) =
      c e*((roundedRadiusSq:ℝ)-radius^2)/(radius^2*(roundedRadiusSq:ℝ)) := by
    field_simp [radius_pos_lt_cap.1.ne', hb'.ne']
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_,?_,?_⟩
  · rw [abs_of_nonneg (div_nonneg hc hp.le),div_le_iff₀ hp]; linarith
  · rw [abs_of_nonneg (div_nonneg hc hb'.le),div_le_iff₀ hb']; linarith
  · rw [hid,abs_div,abs_mul,abs_of_nonneg hc,abs_of_pos (mul_pos hp hb'),abs_sub_comm,
      div_le_iff₀ (mul_pos hp hb')]
    have hmul := mul_le_mul hu hs (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/5)
    norm_num [weightError] at hmul
    linarith

theorem coefficient_error : Energy.Harmonic.HarmonicTensorBounds.mass (trueCoeff-roundedCoeff) ≤ 1/10^9 := by
  have hq e : Energy.Harmonic.HarmonicTensorBounds.mass (quadraticSample trueDiff e-quadraticSample roundedDiff e) ≤ 10/10^12 := by
    rw [quadraticSample,quadraticSample,← smul_sub,Energy.Harmonic.HarmonicTensorBounds.mass_smul]
    exact (mul_le_mul (scalar_bounds e).1 (tensor_bounds e).1 (Energy.Harmonic.HarmonicTensorBounds.mass_nonneg _) (by norm_num)).trans (by norm_num)
  have hqb e : Energy.Harmonic.HarmonicTensorBounds.mass (quadraticSample roundedDiff e) ≤ 4 := by
    rw [quadraticSample,Energy.Harmonic.HarmonicTensorBounds.mass_smul]
    exact (mul_le_mul (scalar_bounds e).1 (tensor_bounds e).2.2.1 (Energy.Harmonic.HarmonicTensorBounds.mass_nonneg _) (by norm_num)).trans (by norm_num)
  have hkb e : Energy.Harmonic.HarmonicTensorBounds.mass (quarticSample roundedDiff roundedRadiusSq e) ≤ 80 := by
    rw [quarticSample,Energy.Harmonic.HarmonicTensorBounds.mass_smul]
    exact (mul_le_mul (scalar_bounds e).2.2.1 (tensor_bounds e).2.2.2 (Energy.Harmonic.HarmonicTensorBounds.mass_nonneg _) (by norm_num)).trans (by norm_num)
  have hk e : Energy.Harmonic.HarmonicTensorBounds.mass (quarticSample trueDiff (radius^2) e-quarticSample roundedDiff roundedRadiusSq e) ≤ 7/10^10 := by
    let A := c e/radius^2
    let B := c e/(roundedRadiusSq:ℝ)
    let P := Energy.Harmonic.HarmonicTensorBounds.quartic (trueDiff e)
    let Q := Energy.Harmonic.HarmonicTensorBounds.quartic (roundedDiff e)
    have hid : quarticSample trueDiff (radius^2) e-quarticSample roundedDiff roundedRadiusSq e =
        A • (P-Q)+(A-B) • Q := by
      funext m; dsimp [A,B,P,Q,quarticSample]; ring
    rw [hid]
    have h := Energy.Harmonic.HarmonicTensorBounds.mass_add_le (A • (P-Q)) ((A-B) • Q)
    rw [Energy.Harmonic.HarmonicTensorBounds.mass_smul,Energy.Harmonic.HarmonicTensorBounds.mass_smul] at h
    have m := mul_le_mul (scalar_bounds e).2.1 (tensor_bounds e).2.1 (Energy.Harmonic.HarmonicTensorBounds.mass_nonneg _) (by norm_num : (0:ℝ) ≤ 5)
    have n := mul_le_mul (scalar_bounds e).2.2.2 (tensor_bounds e).2.2.2 (Energy.Harmonic.HarmonicTensorBounds.mass_nonneg _)
      (by norm_num : (0:ℝ) ≤ 125/10^18)
    dsimp [A,B,P,Q] at h ⊢
    linarith only [h,m,n]
  have w0 := fun e => (mass_positive_close e).1.le
  have dw := fun e => (mass_positive_close e).2
  have q := Energy.Harmonic.HarmonicTensorBounds.weighted_error mass wbar (quadraticSample trueDiff) (quadraticSample roundedDiff)
    weightError (10/10^12) 4 (by norm_num [weightError]) w0 mass_sum dw hq hqb
  have k := Energy.Harmonic.HarmonicTensorBounds.weighted_error mass wbar (quarticSample trueDiff (radius^2)) (quarticSample roundedDiff roundedRadiusSq)
    weightError (7/10^10) 80 (by norm_num [weightError]) w0 mass_sum dw hk hkb
  have hid : Energy.Harmonic.HarmonicTensorBounds.mass (trueCoeff-roundedCoeff) =
      Energy.Harmonic.HarmonicTensorBounds.mass (Energy.Harmonic.HarmonicTensorBounds.weighted mass (quadraticSample trueDiff)-Energy.Harmonic.HarmonicTensorBounds.weighted wbar (quadraticSample roundedDiff)) +
      Energy.Harmonic.HarmonicTensorBounds.mass (Energy.Harmonic.HarmonicTensorBounds.weighted mass (quarticSample trueDiff (radius^2))-Energy.Harmonic.HarmonicTensorBounds.weighted wbar (quarticSample roundedDiff roundedRadiusSq)) := by
    simp [Energy.Harmonic.HarmonicTensorBounds.mass,Fintype.sum_sum_type,trueCoeff,roundedCoeff,coefficient]
  rw [hid]
  norm_num [weightError,Fintype.card_fin] at q k
  linarith only [q,k]

theorem physical_hessian_error (θ h : V) (t : ℝ) :
    |deriv (deriv (fun u => potential mass (physicalHarmonic (Energy.Analytic.CosinePolynomial.line θ h u)) radius)) t -
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal roundedCoeff (Energy.Analytic.CosinePolynomial.line θ h t) h| ≤
      (16/10^9)*∑ i, h i^2 := by
  rw [physical_second]
  have q := Energy.Harmonic.HarmonicFourier.raw_second_error trueCoeff roundedCoeff (Energy.Analytic.CosinePolynomial.line θ h t) h
  exact q.trans (mul_le_mul_of_nonneg_right (by linarith only [coefficient_error])
    (Finset.sum_nonneg fun i _ => sq_nonneg (h i)))

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
