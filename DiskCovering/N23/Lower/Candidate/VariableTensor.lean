module

public import DiskCovering.N23.Lower.Candidate.RootResponse
public import DiskCovering.N23.Lower.Candidate.VariableFourier

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! A uniform tensor perturbation estimate with the 99 individual prices.
The comparison uses the frozen squared-radius number only as an
approximation; the true coefficient has denominator radius squared.
-/
namespace DiskCovering.N23.Lower.Candidate.VariableTensor
open scoped BigOperators
open Energy.Harmonic.HarmonicTensorBounds Energy.Harmonic.HarmonicFourier DiskCovering.N23.Lower.Candidate.Network
noncomputable section

variable {I E : Type*} [Fintype I] [Fintype E]

def quadraticMoment (w : E → ℝ) (D : E → I → ℝ) (c : E → ℝ) : I × I → ℝ :=
  weighted w (fun e => (1-2*c e) • Energy.Harmonic.HarmonicTensorBounds.quadratic (D e))
def quarticMoment (w : E → ℝ) (D : E → I → ℝ) (c : E → ℝ) : (I × I) × (I × I) → ℝ :=
  weighted w (fun e => c e • Energy.Harmonic.HarmonicTensorBounds.quartic (D e))

omit [Fintype E] in
theorem price_bounds (c : E → ℝ) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ 1/4) (e : E) :
    |1-2*c e| ≤ 1 ∧ |c e| ≤ 1/4 := by
  constructor
  · rw [abs_of_nonneg (by linarith [(hc e).1,(hc e).2])]
    linarith [(hc e).1]
  · simpa only [abs_of_nonneg (hc e).1] using (hc e).2

theorem moment_errors (w wbar : E → ℝ) (D Dbar : E → I → ℝ) (c : E → ℝ)
    (ε : ℝ) (hcard : Fintype.card E = 99) (hε : 0 ≤ ε)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ ε)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε)
    (hc : ∀ e, 0 ≤ c e ∧ c e ≤ 1/4) :
    mass (quadraticMoment w D c-quadraticMoment wbar Dbar c) ≤ 406*ε ∧
    mass (quarticMoment w D c-quarticMoment wbar Dbar c) ≤ (857/2)*ε := by
  have he e := rod_tensor_errors (D e) (Dbar e) ε hε (hD e) (hbar e) (hdiff e)
  have hqbar (e : E) : mass (Energy.Harmonic.HarmonicTensorBounds.quadratic (Dbar e)) ≤ 4 := by
    rw [mass_quadratic]
    have h := pow_le_pow_left₀ (mass_nonneg (Dbar e)) (hbar e) 2
    norm_num at h
    exact h
  have hkbar (e : E) : mass (Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e)) ≤ 16 := by
    rw [mass_quartic]
    have h := pow_le_pow_left₀ (mass_nonneg (Dbar e)) (hbar e) 4
    norm_num at h
    exact h
  have hqdiff (e : E) : mass ((1-2*c e) • Energy.Harmonic.HarmonicTensorBounds.quadratic (D e)-
      (1-2*c e) • Energy.Harmonic.HarmonicTensorBounds.quadratic (Dbar e)) ≤ 10*ε := by
    rw [← smul_sub,mass_smul]
    have h := mul_le_mul (price_bounds c hc e).1 (he e).1 (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  have hkdiff (e : E) : mass (c e • Energy.Harmonic.HarmonicTensorBounds.quartic (D e)-
      c e • Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e)) ≤ (65/2)*ε := by
    rw [← smul_sub,mass_smul]
    have h := mul_le_mul (price_bounds c hc e).2 (he e).2 (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)
    nlinarith
  have hqbar' (e : E) : mass ((1-2*c e) • Energy.Harmonic.HarmonicTensorBounds.quadratic (Dbar e)) ≤ 4 := by
    rw [mass_smul]
    have h := mul_le_mul (price_bounds c hc e).1 (hqbar e) (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  have hkbar' (e : E) : mass (c e • Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e)) ≤ 4 := by
    rw [mass_smul]
    have h := mul_le_mul (price_bounds c hc e).2 (hkbar e) (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)
    norm_num at h
    exact h
  have hQ := weighted_error w wbar
    (fun e => (1-2*c e) • Energy.Harmonic.HarmonicTensorBounds.quadratic (D e))
    (fun e => (1-2*c e) • Energy.Harmonic.HarmonicTensorBounds.quadratic (Dbar e))
    ε (10*ε) 4 hε hw hsum hdw hqdiff hqbar'
  have hK := weighted_error w wbar
    (fun e => c e • Energy.Harmonic.HarmonicTensorBounds.quartic (D e))
    (fun e => c e • Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e))
    ε ((65/2)*ε) 4 hε hw hsum hdw hkdiff hkbar'
  rw [hcard,Nat.cast_ofNat] at hQ hK
  constructor <;> dsimp only [quadraticMoment,quarticMoment] <;> nlinarith

theorem approximate_quartic_mass (wbar : E → ℝ) (Dbar : E → I → ℝ) (c : E → ℝ)
    (hw : ∀ e, 0 ≤ wbar e) (hsum : ∑ e, wbar e = 1)
    (hbar : ∀ e, mass (Dbar e) ≤ 2) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ 1/4) :
    mass (quarticMoment wbar Dbar c) ≤ 4 := by
  calc
    _ ≤ ∑ e, |wbar e| *mass (c e • Energy.Harmonic.HarmonicTensorBounds.quartic (Dbar e)) := mass_weighted _ _
    _ ≤ ∑ e, wbar e*4 := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_of_nonneg (hw e),mass_smul,mass_quartic]
      apply mul_le_mul_of_nonneg_left _ (hw e)
      have hp := pow_le_pow_left₀ (mass_nonneg (Dbar e)) (hbar e) 4
      have h := mul_le_mul (price_bounds c hc e).2 hp (by positivity) (by norm_num : (0 : ℝ) ≤ 1/4)
      norm_num at h
      exact h
    _ = 4 := by rw [← Finset.sum_mul,hsum,one_mul]

theorem reciprocal_error (r target ε : ℝ) (hε : 0 ≤ ε)
    (hr : 1/32 ≤ r^2) (ht : 1/32 ≤ target) (hdiff : |r^2-target| ≤ ε) :
    |(r^2)⁻¹| ≤ 32 ∧ |(r^2)⁻¹-target⁻¹| ≤ 1024*ε := by
  have hr0 : 0 < r^2 := by linarith
  have ht0 : 0 < target := by linarith
  constructor
  · rw [abs_of_pos (inv_pos.mpr hr0),inv_eq_one_div,div_le_iff₀ hr0]
    nlinarith
  · have hid : (r^2)⁻¹-target⁻¹ = (target-r^2)/(r^2*target) := by
      have h (x : ℝ) (hx : 0<x) : x⁻¹-target⁻¹ = (target-x)/(x*target) := by
        field_simp [hx.ne',ht0.ne']
      exact h (r^2) hr0
    rw [hid,abs_div,abs_of_pos (mul_pos hr0 ht0),abs_sub_comm]
    apply (div_le_iff₀ (mul_pos hr0 ht0)).mpr
    have hp : (1/1024 : ℝ) ≤ r^2*target := by
      have h := mul_le_mul hr ht (by norm_num : (0 : ℝ) ≤ 1/32) hr0.le
      norm_num at h
      exact h
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hp)]

def approximateCoefficient {n : ℕ} (wbar : E → ℝ) (Dbar : E → Fin n → ℝ)
    (target : ℝ) (c : E → ℝ) : RawMode n → ℝ :=
  Sum.elim (quadraticMoment wbar Dbar c) (target⁻¹ • quarticMoment wbar Dbar c)

theorem coefficient_split {n : ℕ} (w : E → ℝ) (D : E → Fin n → ℝ) (r : ℝ) (c : E → ℝ) :
    DiskCovering.N23.Lower.Candidate.VariableFourier.coefficient w D r c =
      Sum.elim (quadraticMoment w D c) ((r^2)⁻¹ • quarticMoment w D c) := by
  funext m
  rcases m with p | p
  · simp only [DiskCovering.N23.Lower.Candidate.VariableFourier.coefficient,Sum.elim_inl,quadraticMoment,weighted,
      Pi.smul_apply,smul_eq_mul,Energy.Harmonic.HarmonicTensorBounds.quadratic,tensor]
    apply Finset.sum_congr rfl
    intro e _
    ring
  · simp only [DiskCovering.N23.Lower.Candidate.VariableFourier.coefficient,Sum.elim_inr,quarticMoment,weighted,
      Pi.smul_apply,smul_eq_mul,Energy.Harmonic.HarmonicTensorBounds.quartic,Energy.Harmonic.HarmonicTensorBounds.quadratic,tensor,
      Finset.mul_sum,div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro e _
    ring

theorem coefficient_error {n : ℕ} (w wbar : E → ℝ) (D Dbar : E → Fin n → ℝ)
    (r target ε : ℝ) (c : E → ℝ)
    (hcard : Fintype.card E = 99) (hε : 0 ≤ ε)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hwb : ∀ e, 0 ≤ wbar e) (hsumb : ∑ e, wbar e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ ε)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε)
    (hc : ∀ e, 0 ≤ c e ∧ c e ≤ 1/4)
    (hr : 1/32 ≤ r^2) (ht : 1/32 ≤ target) (htarget : |r^2-target| ≤ ε) :
    mass (DiskCovering.N23.Lower.Candidate.VariableFourier.coefficient w D r c-approximateCoefficient wbar Dbar target c) ≤ 20000*ε := by
  obtain ⟨hQ,hK⟩ := moment_errors w wbar D Dbar c ε hcard hε hw hsum hdw hD hbar hdiff hc
  have hB := approximate_quartic_mass wbar Dbar c hwb hsumb hbar hc
  obtain ⟨hα,hdα⟩ := reciprocal_error r target ε hε hr ht htarget
  let K := quarticMoment w D c
  let Kb := quarticMoment wbar Dbar c
  have hsplit : (r^2)⁻¹ • K-target⁻¹ • Kb =
      (r^2)⁻¹ • (K-Kb)+((r^2)⁻¹-target⁻¹) • Kb := by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
    ring
  have hscaled : mass ((r^2)⁻¹ • K-target⁻¹ • Kb) ≤ 17808*ε := by
    rw [hsplit]
    have hm := mass_add_le ((r^2)⁻¹ • (K-Kb)) (((r^2)⁻¹-target⁻¹) • Kb)
    rw [mass_smul,mass_smul] at hm
    have h1 := mul_le_mul hα hK (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 32)
    have h2 := mul_le_mul hdα hB (mass_nonneg _) (by positivity : (0 : ℝ) ≤ 1024*ε)
    nlinarith
  have hid : mass (DiskCovering.N23.Lower.Candidate.VariableFourier.coefficient w D r c-approximateCoefficient wbar Dbar target c) =
      mass (quadraticMoment w D c-quadraticMoment wbar Dbar c)+
        mass ((r^2)⁻¹ • K-target⁻¹ • Kb) := by
    rw [coefficient_split]
    simp only [approximateCoefficient,mass,Pi.sub_apply,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr]
    rfl
  rw [hid]
  nlinarith

def rootCoefficient : RawMode 15 → ℝ :=
  DiskCovering.N23.Lower.Candidate.VariableFourier.coefficient DiskCovering.N23.Lower.Candidate.RootResponse.weight DiskCovering.N23.Lower.Candidate.RootResponse.difference radius
    (fun e => (DiskCovering.N23.Lower.Candidate.Input.penalty e : ℝ))
def frozenCoefficient : RawMode 15 → ℝ :=
  approximateCoefficient (fun e => (DiskCovering.N23.Lower.Candidate.RootResponse.approximateWeight e : ℝ))
    DiskCovering.N23.Lower.Candidate.RootResponse.approximateDifference (DiskCovering.N23.Lower.Candidate.RootResponse.squaredRadiusProposal : ℝ)
      (fun e => (DiskCovering.N23.Lower.Candidate.Input.penalty e : ℝ))

theorem root_coefficient_error : mass (rootCoefficient-frozenCoefficient) ≤ 20000*(DiskCovering.N23.Lower.Candidate.RootResponse.error : ℝ) := by
  apply coefficient_error _ _ _ _ radius (DiskCovering.N23.Lower.Candidate.RootResponse.squaredRadiusProposal : ℝ)
    (DiskCovering.N23.Lower.Candidate.RootResponse.error : ℝ) _ (by decide) (by norm_num [DiskCovering.N23.Lower.Candidate.RootResponse.error])
    (fun e => (DiskCovering.N23.Lower.Candidate.RootStress.exactWeight_positive e).le) DiskCovering.N23.Lower.Candidate.RootStress.exactWeight_sum
    (fun e => by exact_mod_cast (DiskCovering.N23.Lower.Candidate.Input.weights_positive e).le)
    (by exact_mod_cast DiskCovering.N23.Lower.Candidate.Input.weights_sum)
  · intro e
    exact (DiskCovering.N23.Lower.Candidate.RootResponse.weight_error e).trans (by norm_num [DiskCovering.N23.Lower.Candidate.RootResponse.weightError,DiskCovering.N23.Lower.Candidate.RootResponse.error])
  · exact DiskCovering.N23.Lower.Candidate.RootResponse.difference_mass
  · exact DiskCovering.N23.Lower.Candidate.RootResponse.approximateDifference_mass
  · exact DiskCovering.N23.Lower.Candidate.RootResponse.difference_error
  · intro e
    constructor
    · exact_mod_cast DiskCovering.N23.Lower.Candidate.Network.penalty_nonneg e
    · have h := (DiskCovering.N23.Lower.Candidate.Input.penalty_bounds e).2
      have hh : DiskCovering.N23.Lower.Candidate.Input.penalty e ≤ (1/4 : ℚ) := h.trans (by norm_num)
      have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
      norm_num [Rat.cast_div] at hh' ⊢
      exact hh'
  · exact DiskCovering.N23.Lower.Candidate.RootResponse.radius_square_lower
  · exact DiskCovering.N23.Lower.Candidate.RootResponse.squaredRadiusProposal_lower
  · exact DiskCovering.N23.Lower.Candidate.RootResponse.radius_square_error

end
end DiskCovering.N23.Lower.Candidate.VariableTensor
