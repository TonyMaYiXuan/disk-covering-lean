module

public import DiskCovering.Energy.Harmonic.HarmonicCoefficientBounds

@[expose] public section

/-! N11-only c=1/6 specialization. The original shared c=3/16 module is
unchanged. Tensor moments and their generic 190/850/32 perturbation bounds
are reused directly. -/
namespace DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11
open scoped BigOperators
open Energy.Harmonic.HarmonicTensorBounds
noncomputable section
variable {I E : Type*} [Fintype I] [Fintype E]

def strengthenedCoefficients (w : E → ℝ) (D : E → I → ℝ) (target : ℝ) :
    (I × I) ⊕ ((I × I) × (I × I)) → ℝ :=
  Sum.elim ((2/3 : ℝ) • quadraticMoment w D) (((1/6 : ℝ)/target) • quarticMoment w D)

theorem variance_multiplier_error (r target ε : ℝ) (hε : 0 ≤ ε)
    (hr : (1/8 : ℝ) ≤ r^2) (ht : (1/8 : ℝ) ≤ target)
    (hdiff : |r^2-target| ≤ ε) :
    |(1/6 : ℝ)/r^2| ≤ 3/2 ∧
      |(1/6 : ℝ)/r^2-(1/6 : ℝ)/target| ≤ 12*ε := by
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
    have hp : (1/64 : ℝ) ≤ r^2*target := by
      have h := mul_le_mul hr ht (by norm_num : (0 : ℝ) ≤ 1/8) hr0.le
      norm_num at h
      exact h
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hp)]

theorem strengthened_coefficient_error (w wbar : E → ℝ) (D Dbar : E → I → ℝ)
    (r target ε : ℝ) (hcard : Fintype.card E = 45)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/45)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e-wbar e| ≤ ε)
    (hD : ∀ e, mass (D e) ≤ 3) (hbar : ∀ e, mass (Dbar e) ≤ 2)
    (hdiff : ∀ e, mass (D e-Dbar e) ≤ 2*ε)
    (hr : (1/8 : ℝ) ≤ r^2) (ht : (1/8 : ℝ) ≤ target)
    (htarget : |r^2-target| ≤ ε) :
    mass (strengthenedCoefficients w D (r^2)-strengthenedCoefficients wbar Dbar target) ≤ 2000*ε := by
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
  have hscaled : mass (α • quarticMoment w D-β • quarticMoment wbar Dbar) ≤ 1659*ε := by
    rw [hsplit]
    have hm := mass_add_le
      (α • (quarticMoment w D-quarticMoment wbar Dbar)) ((α-β) • quarticMoment wbar Dbar)
    rw [mass_smul, mass_smul] at hm
    have h1 := mul_le_mul hα hK (mass_nonneg _) (by norm_num : (0 : ℝ) ≤ 3/2)
    have h2 := mul_le_mul hdα hB (mass_nonneg _) (by positivity : (0 : ℝ) ≤ 12*ε)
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
end DiskCovering.N11.Lower.Candidate.CandidateSixthTensor11
