module

public import DiskCovering.Energy.Harmonic.HarmonicTensorBounds

@[expose] public section

/-! Explicit perturbation budgets for the nonconstant target-variance
coefficients at c = 1/6. The argument uses finite tensor sums before
Fourier grouping. The target parameter denotes a local squared radius,
not an independently defined root. -/

namespace DiskCovering.N14.Lower.Candidate.CoefficientBounds
open Energy.Harmonic.HarmonicTensorBounds
open scoped BigOperators
noncomputable section
variable {I E : Type*} [Fintype I] [Fintype E]

def quadraticMoment (w : E → ℝ) (D : E → I → ℝ) : I × I → ℝ :=
  weighted w (fun e => quadratic (D e))

def quarticMoment (w : E → ℝ) (D : E → I → ℝ) : (I × I) × (I × I) → ℝ :=
  weighted w (fun e => quartic (D e))

def strengthenedCoefficients (w : E → ℝ) (D : E → I → ℝ) (target : ℝ) :
    (I × I) ⊕ ((I × I) × (I × I)) → ℝ :=
  Sum.elim ((2/3 : ℝ) • quadraticMoment w D) (((1/6 : ℝ)/target) • quarticMoment w D)

theorem weighted_moment_errors (w wbar : E → ℝ) (D Dbar : E → I → ℝ)
    (ε : ℝ) (hcard : Fintype.card E = 44) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/44)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ ε)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε) :
    mass (quadraticMoment w D-quadraticMoment wbar Dbar) ≤ 190*ε ∧
    mass (quarticMoment w D-quarticMoment wbar Dbar) ≤ 850*ε ∧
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
    have h2 : mass (wbar-w) ≤ 44*ε := by
      calc
        _ ≤ ∑ _e : E, ε := Finset.sum_le_sum (fun e _ => by
          simpa only [Pi.sub_apply, abs_sub_comm] using hdw e)
        _ = _ := by simp [hcard]
    have h3 := mass_le_mass_sub_add wbar w
    linarith
  have hQ := weighted_error w wbar (fun e => quadratic (D e)) (fun e => quadratic (Dbar e))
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

theorem variance_multiplier_error (r target ε : ℝ) (hε : 0 ≤ ε)
    (hr : (1/10 : ℝ) ≤ r^2) (ht : (1/10 : ℝ) ≤ target)
    (hdiff : |r^2-target| ≤ ε) :
    |(1/6 : ℝ)/r^2| ≤ 2 ∧
      |(1/6 : ℝ)/r^2-(1/6 : ℝ)/target| ≤ 17*ε := by
  have hr0 : 0 < r^2 := by linarith
  have ht0 : 0 < target := by linarith
  have hrne : r ≠ 0 := by intro h; simp [h] at hr0
  constructor
  · rw [abs_of_nonneg (div_nonneg (by norm_num) hr0.le)]
    apply (div_le_iff₀ hr0).mpr
    linarith
  · have hid : (1/6 : ℝ)/r^2-(1/6 : ℝ)/target =
        (1/6 : ℝ)*(target-r^2)/(r^2*target) := by
      field_simp [hrne, ne_of_gt ht0]
    rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hr0 ht0)]
    norm_num
    apply (div_le_iff₀ (mul_pos hr0 ht0)).mpr
    have hd : |target-r^2| ≤ ε := by rwa [abs_sub_comm]
    have hp : (1/100 : ℝ) ≤ r^2*target := by
      have h := mul_le_mul hr ht (by norm_num : (0 : ℝ) ≤ 1/10) hr0.le
      norm_num at h
      exact h
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hp)]

theorem strengthened_coefficient_error (w wbar : E → ℝ) (D Dbar : E → I → ℝ)
    (r target ε : ℝ) (hcard : Fintype.card E = 44)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/44)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ ε)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε)
    (hr : (1/10 : ℝ) ≤ r^2) (ht : (1/10 : ℝ) ≤ target)
    (htarget : |r^2-target| ≤ ε) :
    mass (strengthenedCoefficients w D (r^2)-strengthenedCoefficients wbar Dbar target) ≤ 3000*ε := by
  obtain ⟨hQ, hK, hB⟩ := weighted_moment_errors w wbar D Dbar ε hcard hε hsmall
    hw hsum hdw hD hbar hdiff
  obtain ⟨hα, hdα⟩ := variance_multiplier_error r target ε hε hr ht htarget
  let α : ℝ := (1/6 : ℝ)/r^2
  let β : ℝ := (1/6 : ℝ)/target
  have hsplit : α • quarticMoment w D - β • quarticMoment wbar Dbar =
      α • (quarticMoment w D-quarticMoment wbar Dbar) + (α-β) • quarticMoment wbar Dbar := by
    funext p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hscaled : mass (α • quarticMoment w D-β • quarticMoment wbar Dbar) ≤ 2244*ε := by
    rw [hsplit]
    have hm := mass_add_le
      (α • (quarticMoment w D-quarticMoment wbar Dbar)) ((α-β) • quarticMoment wbar Dbar)
    rw [mass_smul, mass_smul] at hm
    have h1 := mul_le_mul hα hK (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul hdα hB (mass_nonneg _) (by positivity : (0 : ℝ) ≤ 17*ε)
    change |α| * _ ≤ _ at h1
    change |α-β| * _ ≤ _ at h2
    nlinarith [hm, h1, h2]
  have hm : mass (strengthenedCoefficients w D (r^2)-strengthenedCoefficients wbar Dbar target) =
      (2/3 : ℝ) * mass (quadraticMoment w D-quadraticMoment wbar Dbar) +
        mass (α • quarticMoment w D-β • quarticMoment wbar Dbar) := by
    unfold strengthenedCoefficients mass
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hq (p : I × I) : |(2/3 : ℝ)*quadraticMoment w D p-(2/3 : ℝ)*quadraticMoment wbar Dbar p| =
        (2/3 : ℝ)*|quadraticMoment w D p-quadraticMoment wbar Dbar p| := by
      rw [← mul_sub, abs_mul]
      norm_num
    simp_rw [hq]
    simp only [← Finset.mul_sum]
    rfl
  rw [hm]
  have hq := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 2/3)
  nlinarith

end
end DiskCovering.N14.Lower.Candidate.CoefficientBounds
