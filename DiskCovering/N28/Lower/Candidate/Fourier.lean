module

public import DiskCovering.N28.Lower.Candidate.ChordBudget
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial
meta import DiskCovering.N28.Lower.Candidate.ChordBudget
meta import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial

@[expose] public section

/-! The coefficient tensor is the expansion at c = 2/25 for the actual 113
rods. Its mass bounds the directional second derivative before grouping
opposite frequencies. The checked dyadic proposal is scaled by its own
local squared radius. -/
namespace DiskCovering.N28.Lower.Candidate.Fourier
open Root (rootLowerQ radius_bracket radius_pos)
open DiskCovering.Energy.Harmonic (targetVarianceGap)
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicTensorBounds
noncomputable section
variable {I E : Type*} [Fintype I] [Fintype E]

def coefficients (w : E → ℝ) (D : E → I → ℝ) (target : ℝ) :
    (I × I) ⊕ ((I × I) × (I × I)) → ℝ :=
  Sum.elim ((21/25 : ℝ) • quadraticMoment w D) (((2/25 : ℝ)/target) • quarticMoment w D)

private theorem moment_errors (w wbar : E → ℝ) (D Dbar : E → I → ℝ)
    (ε : ℝ) (hcard : Fintype.card E = 113) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/113)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ ε)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε) :
    mass (quadraticMoment w D-quadraticMoment wbar Dbar) ≤ 462*ε ∧
    mass (quarticMoment w D-quarticMoment wbar Dbar) ≤ 1938*ε ∧
    mass (quarticMoment wbar Dbar) ≤ 32 := by
  have he e := rod_tensor_errors (D e) (Dbar e) ε hε (hD e) (hbar e) (hdiff e)
  have hq e : mass (quadratic (Dbar e)) ≤ 4 := by
    rw [mass_quadratic]
    have h0 := mass_nonneg (Dbar e)
    have hb := hbar e
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hb)]
  have hk e : mass (quartic (Dbar e)) ≤ 16 := by
    rw [mass_quartic]
    have h := pow_le_pow_left₀ (mass_nonneg (Dbar e)) (hbar e) 4
    norm_num at h
    exact h
  have hW : mass wbar ≤ 2 := by
    have h1 : mass w = 1 := by simp [mass, abs_of_nonneg (hw _), hsum]
    have h2 : mass (wbar-w) ≤ 113*ε := by
      calc
        _ ≤ ∑ _e : E, ε := Finset.sum_le_sum (fun e _ => by
          simpa only [Pi.sub_apply, abs_sub_comm] using hdw e)
        _ = _ := by simp [hcard]
    have h3 := mass_le_mass_sub_add wbar w
    linarith
  have hQ := weighted_error w wbar (fun e => DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic (D e)) (fun e => quadratic (Dbar e))
    ε (10*ε) 4 hε hw hsum hdw (fun e => (he e).1) hq
  have hK := weighted_error w wbar (fun e => quartic (D e)) (fun e => quartic (Dbar e))
    ε (130*ε) 16 hε hw hsum hdw (fun e => (he e).2) hk
  rw [hcard] at hQ hK
  refine ⟨?_, ?_, ?_⟩
  · change mass (quadraticMoment w D-quadraticMoment wbar Dbar) ≤ _ at hQ
    norm_num at hQ
    linarith
  · change mass (quarticMoment w D-quarticMoment wbar Dbar) ≤ _ at hK
    norm_num at hK
    linarith
  · calc
      _ ≤ ∑ e, |wbar e| * mass (quartic (Dbar e)) := mass_weighted _ _
      _ ≤ ∑ e, |wbar e| * 16 := Finset.sum_le_sum
        (fun e _ => mul_le_mul_of_nonneg_left (hk e) (abs_nonneg _))
      _ = mass wbar * 16 := by rw [← Finset.sum_mul]; rfl
      _ ≤ 32 := by linarith

private theorem multiplier_error (r target ε : ℝ) (hε : 0 ≤ ε)
    (hr : (1/20 : ℝ) ≤ r^2) (ht : (1/20 : ℝ) ≤ target)
    (hdiff : |r^2-target| ≤ ε) :
    |(2/25 : ℝ)/r^2| ≤ 2 ∧
      |(2/25 : ℝ)/r^2-(2/25 : ℝ)/target| ≤ 32*ε := by
  have hr0 : 0 < r^2 := by linarith
  have ht0 : 0 < target := by linarith
  have hrne : r ≠ 0 := by intro h; simp [h] at hr0
  constructor
  · rw [abs_of_nonneg (div_nonneg (by norm_num) hr0.le)]
    apply (div_le_iff₀ hr0).mpr
    linarith
  · have hid : (2/25 : ℝ)/r^2-(2/25 : ℝ)/target =
        (2/25 : ℝ)*(target-r^2)/(r^2*target) := by
      field_simp [hrne, ne_of_gt ht0]
    rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hr0 ht0)]
    norm_num
    apply (div_le_iff₀ (mul_pos hr0 ht0)).mpr
    have hd : |target-r^2| ≤ ε := by rwa [abs_sub_comm]
    have hp : (1/400 : ℝ) ≤ r^2*target := by
      have h := mul_le_mul hr ht (by norm_num : (0 : ℝ) ≤ 1/20) hr0.le
      norm_num at h
      exact h
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hp)]

private theorem coefficient_error (w wbar : E → ℝ) (D Dbar : E → I → ℝ)
    (r target ε : ℝ) (hcard : Fintype.card E = 113)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/113)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ ε)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε)
    (hr : (1/20 : ℝ) ≤ r^2) (ht : (1/20 : ℝ) ≤ target)
    (htarget : |r^2-target| ≤ ε) :
    mass (coefficients w D (r^2)-coefficients wbar Dbar target) ≤ 6000*ε := by
  obtain ⟨hQ, hK, hB⟩ := moment_errors w wbar D Dbar ε hcard hε hsmall
    hw hsum hdw hD hbar hdiff
  obtain ⟨hα, hdα⟩ := multiplier_error r target ε hε hr ht htarget
  let α : ℝ := (2/25 : ℝ)/r^2
  let β : ℝ := (2/25 : ℝ)/target
  have hsplit : α • quarticMoment w D - β • quarticMoment wbar Dbar =
      α • (quarticMoment w D-quarticMoment wbar Dbar) + (α-β) • quarticMoment wbar Dbar := by
    funext p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hscaled : mass (α • quarticMoment w D-β • quarticMoment wbar Dbar) ≤ 4900*ε := by
    rw [hsplit]
    have hm := mass_add_le
      (α • (quarticMoment w D-quarticMoment wbar Dbar)) ((α-β) • quarticMoment wbar Dbar)
    rw [mass_smul, mass_smul] at hm
    have h1 := mul_le_mul hα hK (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul hdα hB (mass_nonneg _) (by positivity : (0 : ℝ) ≤ 32*ε)
    change |α| * _ ≤ _ at h1
    change |α-β| * _ ≤ _ at h2
    nlinarith [hm, h1, h2]
  have hm : mass (coefficients w D (r^2)-coefficients wbar Dbar target) =
      (21/25 : ℝ) * mass (quadraticMoment w D-quadraticMoment wbar Dbar) +
        mass (α • quarticMoment w D-β • quarticMoment wbar Dbar) := by
    unfold coefficients mass
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hq (p : I × I) : |(21/25 : ℝ)*quadraticMoment w D p-(21/25 : ℝ)*quadraticMoment wbar Dbar p| =
        (21/25 : ℝ)*|quadraticMoment w D p-quadraticMoment wbar Dbar p| := by
      rw [← mul_sub, abs_mul]
      norm_num
    simp_rw [hq]
    simp only [← Finset.mul_sum]
    rfl
  rw [hm]
  have hq := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 21/25)
  nlinarith

open DiskCovering.Energy.Harmonic.HarmonicFourier

theorem evaluate28 {n : ℕ} {E : Type*} [Fintype E]
    (w : E → ℝ) (D : E → Fin n → ℝ) (target : ℝ) (θ : Fin n → ℝ) :
    DiskCovering.Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal (coefficients w D target) θ =
      (21/25 : ℝ) * (∑ e, w e * DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (D e) θ) +
        ((2/25 : ℝ)/target) * (∑ e, w e * DiskCovering.Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
  unfold DiskCovering.Energy.Analytic.CosinePolynomial.evaluate
  rw [Fintype.sum_sum_type]
  simp only [coefficients, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul, raw_phase_pair, raw_phase_fourth, mul_assoc, ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [quadraticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp [DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic, tensor, DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic, Fintype.sum_prod_type]
  · congr 1
    rw [quarticMoment, weighted_pairing]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp only [DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic, DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic, tensor,
      Fintype.sum_prod_type, DiskCovering.Energy.Harmonic.HarmonicFourier.quartic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem targetVariance28 {n : ℕ} {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (T : V → Fin n → ℝ)
    (θ : Fin n → ℝ) (r : ℝ) (hr : r ≠ 0) (hsum : ∑ e, w e = 1) :
    targetVarianceGap edges w (realization T θ) r (2/25) =
      DiskCovering.Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal
        (coefficients w (difference edges T) (r^2)) θ + ((2/25 : ℝ)-1)*r^2 := by
  rw [targetVariance_expansion edges w T θ r (2/25) hr hsum, evaluate28]
  norm_num

open DiskCovering.N28.Lower.Candidate.Response DiskCovering.N28.Lower.Candidate.ChordBudget

def trueRow (v : Fin 71) (j : Fin 16) : ℝ := DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse exactMatrix (DiskCovering.N28.Lower.Candidate.Response.index v) j
def exactD := difference rods trueRow
def proposalD (e : Fin 113) (j : Fin 16) : ℝ := (diff e j : ℝ)
def proposalW (e : Fin 113) : ℝ := (weightDyadicQ e : ℝ)
def eps : ℝ := 2/10^22

private theorem radius_check :
    (Root.fits Root.inputBox (Root.square (.coord 28)) ⟨radiusSqQ-1/10^22,radiusSqQ+1/10^22⟩ = true) ∧
    (1/20 : ℚ) ≤ radiusSqQ ∧ (∀ e, ∑ j, |diff e j| ≤ 2) ∧
    (∀ e, |weightHiQ e-weightDyadicQ e| ≤ 1/10^22) := by native_decide

theorem coefficient_mass :
    mass (coefficients criticalWeight exactD (radius^2)-
      coefficients proposalW proposalD (radiusSqQ : ℝ)) ≤ 6000*eps := by
  have hbar (e : Fin 113) : mass (proposalD e) ≤ 2 := by
    unfold mass proposalD
    exact_mod_cast radius_check.2.2.1 e
  have hd (e : Fin 113) : mass (exactD e-proposalD e) ≤ 2*eps := by
    let err := fun v j => trueRow v j-(fullQ v j : ℝ)
    have ha : mass (err (rods e).1) ≤ eps := full_error _
    have hb : mass (err (rods e).2) ≤ eps := full_error _
    have hv : exactD e-proposalD e = err (rods e).1-err (rods e).2 := by
      funext j
      simp [Pi.sub_apply,exactD,difference,proposalD,diff,err]
      ring
    rw [hv]
    linarith [mass_sub_le (err (rods e).1) (err (rods e).2)]
  have hdtrue (e : Fin 113) : mass (exactD e) ≤ 3 := by
    have hh := mass_le_mass_sub_add (exactD e) (proposalD e)
    have he := hd e
    norm_num [eps] at he
    linarith [hbar e]
  have hwt (e : Fin 113) : |criticalWeight e-proposalW e| ≤ eps := by
    have hh : ((|weightHiQ e-weightDyadicQ e| : ℚ) : ℝ) ≤ ((1/10^22 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (radius_check.2.2.2 e)
    push_cast at hh
    have he := abs_sub_le (criticalWeight e) (weightHiQ e : ℝ) (weightDyadicQ e : ℝ)
    have hw := weight_error e
    unfold eps proposalW
    linarith
  have hrlo : (9/40 : ℝ) ≤ radius := by
    have hh := radius_bracket.1
    norm_num [rootLowerQ] at hh
    linarith
  have hsq : (1/20 : ℝ) ≤ radius^2 := by
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 9/40) hrlo]
  obtain ⟨hl,hu⟩ := (Root.fits_sound Root.exactRoot_isRoot.1 radius_check.1).2
  simp only [Upper.eval_square,Root.Expr.eval] at hl hu
  change ((radiusSqQ-1/10^22 : ℚ) : ℝ) ≤ radius^2 at hl
  change radius^2 ≤ ((radiusSqQ+1/10^22 : ℚ) : ℝ) at hu
  push_cast at hl hu
  have hsbar : ((1/20 : ℚ) : ℝ) ≤ (radiusSqQ : ℝ) := Rat.cast_le.mpr radius_check.2.1
  push_cast at hsbar
  apply coefficient_error criticalWeight proposalW exactD proposalD radius (radiusSqQ : ℝ) eps
    (by simp) (by norm_num [eps]) (by norm_num [eps]) (fun e => (weight_positive e).le)
    weight_sum hwt hdtrue hbar hd hsq hsbar
  unfold eps
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def exactCoefficients := coefficients criticalWeight exactD (radius^2)
def dyadicCoefficients := coefficients proposalW proposalD (radiusSqQ : ℝ)

theorem variance_as_fourier (θ : Fin 16 → ℝ) :
    targetVarianceGap rods criticalWeight (harmonicNodes θ) radius (2/25) =
      DiskCovering.Energy.Analytic.CosinePolynomial.evaluate rawFrequencyReal exactCoefficients θ + ((2/25:ℝ)-1)*radius^2 :=
  targetVariance28 rods criticalWeight trueRow θ radius radius_pos.ne' weight_sum

theorem hessian_error (θ h : Fin 16 → ℝ) :
    |DiskCovering.Energy.Analytic.CosinePolynomial.second rawFrequencyReal exactCoefficients θ h -
      DiskCovering.Energy.Analytic.CosinePolynomial.second rawFrequencyReal dyadicCoefficients θ h| ≤
      (∑ j, h j^2)/10^15 := by
  have hh := raw_second_error exactCoefficients dyadicCoefficients θ h
  have hc : 16*mass (exactCoefficients-dyadicCoefficients) ≤ 1/10^15 := by
    have hb := coefficient_mass
    change mass (exactCoefficients-dyadicCoefficients) ≤ 6000*eps at hb
    norm_num [eps] at hb
    linarith
  have hn : 0 ≤ ∑ j, h j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ _ := hh
    _ ≤ (1/10^15)*(∑ j, h j^2) := mul_le_mul_of_nonneg_right hc hn
    _ = _ := by ring

end
end DiskCovering.N28.Lower.Candidate.Fourier
