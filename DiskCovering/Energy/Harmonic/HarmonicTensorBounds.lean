module

public import Mathlib.Tactic

@[expose] public section

/-! Finite coefficient perturbation estimates for the quadratic and quartic
harmonic tensors. These estimates do not assume that the true response has
nonnegative rows: a row-norm enclosure suffices. Grouping equal or opposite
Fourier modes can only decrease the resulting coefficient error. -/

namespace DiskCovering.Energy.Harmonic.HarmonicTensorBounds
open scoped BigOperators
noncomputable section
variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]

def mass (f : I → ℝ) : ℝ := ∑ i, |f i|

theorem mass_nonneg (f : I → ℝ) : 0 ≤ mass f :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem mass_add_le (f g : I → ℝ) : mass (f + g) ≤ mass f + mass g := by
  simpa only [mass, Pi.add_apply, Finset.sum_add_distrib] using
    Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => abs_add_le (f i) (g i))

theorem mass_sub_le (f g : I → ℝ) : mass (f-g) ≤ mass f + mass g := by
  unfold mass
  simpa only [Pi.sub_apply, Finset.sum_add_distrib] using
    Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => abs_sub (f i) (g i))

theorem mass_le_mass_sub_add (f g : I → ℝ) : mass f ≤ mass (f-g) + mass g := by
  have h := mass_add_le (f-g) g
  simpa only [sub_add_cancel] using h

theorem mass_smul (a : ℝ) (f : I → ℝ) : mass (a • f) = |a| * mass f := by
  simp [mass, abs_mul, Finset.mul_sum]

def tensor (f : I → ℝ) (g : J → ℝ) : I × J → ℝ := fun p => f p.1 * g p.2

theorem mass_tensor (f : I → ℝ) (g : J → ℝ) :
    mass (tensor f g) = mass f * mass g := by
  simp only [mass, tensor, Fintype.sum_prod_type, abs_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem mass_tensor_sub (f fbar : I → ℝ) (g gbar : J → ℝ) :
    mass (tensor f g - tensor fbar gbar) ≤
      mass (f - fbar) * mass g + mass fbar * mass (g - gbar) := by
  have ht : tensor f g - tensor fbar gbar =
      tensor (f-fbar) g + tensor fbar (g-gbar) := by
    funext p
    simp only [tensor, Pi.sub_apply, Pi.add_apply]
    ring
  rw [ht]
  exact (mass_add_le _ _).trans_eq (by rw [mass_tensor, mass_tensor])

def quadratic (f : I → ℝ) : I × I → ℝ := tensor f f
def quartic (f : I → ℝ) : (I × I) × (I × I) → ℝ := tensor (quadratic f) (quadratic f)

theorem mass_quadratic (f : I → ℝ) : mass (quadratic f) = (mass f)^2 := by
  rw [quadratic, mass_tensor, pow_two]

theorem mass_quartic (f : I → ℝ) : mass (quartic f) = (mass f)^4 := by
  rw [quartic, mass_tensor, mass_quadratic]
  ring

theorem quadratic_error (f fbar : I → ℝ) :
    mass (quadratic f - quadratic fbar) ≤ (mass f + mass fbar) * mass (f-fbar) := by
  have h := mass_tensor_sub f fbar f fbar
  dsimp only [quadratic]
  nlinarith only [h]

theorem quartic_error (f fbar : I → ℝ) :
    mass (quartic f - quartic fbar) ≤
      ((mass f)^2 + (mass fbar)^2) * (mass f + mass fbar) * mass (f-fbar) := by
  have h := quadratic_error (quadratic f) (quadratic fbar)
  rw [mass_quadratic, mass_quadratic] at h
  exact h.trans (by
    have hm := mul_le_mul_of_nonneg_left (quadratic_error f fbar)
      (add_nonneg (sq_nonneg (mass f)) (sq_nonneg (mass fbar)))
    nlinarith only [hm])

def weighted (w : E → ℝ) (f : E → I → ℝ) : I → ℝ := fun i => ∑ e, w e * f e i

theorem mass_weighted (w : E → ℝ) (f : E → I → ℝ) :
    mass (weighted w f) ≤ ∑ e, |w e| * mass (f e) := by
  unfold mass weighted
  calc
    _ ≤ ∑ i, ∑ e, |w e * f e i| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp [abs_mul, Finset.mul_sum]

/-- The true weights are normalized; proposal weights need no sign or
normalization assumption in this perturbation identity. -/
theorem weighted_error (w wbar : E → ℝ) (f fbar : E → I → ℝ)
    (ε L B : ℝ) (hε : 0 ≤ ε)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hdw : ∀ e, |w e - wbar e| ≤ ε)
    (hdf : ∀ e, mass (f e - fbar e) ≤ L)
    (hbar : ∀ e, mass (fbar e) ≤ B) :
    mass (weighted w f - weighted wbar fbar) ≤ L + (Fintype.card E : ℝ) * ε * B := by
  have ht : weighted w f - weighted wbar fbar =
      weighted w (fun e => f e - fbar e) + weighted (w-wbar) fbar := by
    funext i
    simp only [weighted, Pi.sub_apply, Pi.add_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [ht]
  have h1 : mass (weighted w (fun e => f e-fbar e)) ≤ L := by
    calc
      _ ≤ ∑ e, |w e| * mass (f e-fbar e) := mass_weighted _ _
      _ ≤ ∑ e, w e * L := by
        apply Finset.sum_le_sum
        intro e _
        rw [abs_of_nonneg (hw e)]
        exact mul_le_mul_of_nonneg_left (hdf e) (hw e)
      _ = L := by rw [← Finset.sum_mul, hsum, one_mul]
  have h2 : mass (weighted (w-wbar) fbar) ≤ (Fintype.card E : ℝ) * ε * B := by
    calc
      _ ≤ ∑ e, |w e-wbar e| * mass (fbar e) := mass_weighted _ _
      _ ≤ ∑ _e : E, ε * B := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul (hdw e) (hbar e) (mass_nonneg _) hε
      _ = _ := by simp; ring
  exact (mass_add_le _ _).trans (add_le_add h1 h2)

/-- A conservative enclosure avoids a separate maximum-principle argument
for probability rows of the true response. It remains far below the actual
candidate's coefficient-error budget. -/
theorem rod_tensor_errors (f fbar : I → ℝ) (ε : ℝ) (_hε : 0 ≤ ε)
    (hf : mass f ≤ 3) (hbar : mass fbar ≤ 2) (hdiff : mass (f-fbar) ≤ 2*ε) :
    mass (quadratic f - quadratic fbar) ≤ 10*ε ∧
    mass (quartic f - quartic fbar) ≤ 130*ε := by
  have hq := quadratic_error f fbar
  have ht := quartic_error f fbar
  have hf0 := mass_nonneg f
  have hb0 := mass_nonneg fbar
  have hd0 := mass_nonneg (f-fbar)
  have hs : mass f + mass fbar ≤ 5 := by linarith
  have hss : (mass f)^2 + (mass fbar)^2 ≤ 13 := by
    nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hf), mul_nonneg hb0 (sub_nonneg.mpr hbar)]
  constructor
  · calc
      _ ≤ (mass f+mass fbar) * mass (f-fbar) := hq
      _ ≤ 5 * (2*ε) := mul_le_mul hs hdiff hd0 (by norm_num)
      _ = _ := by ring
  · calc
      _ ≤ ((mass f)^2 + (mass fbar)^2) * (mass f + mass fbar) * mass (f-fbar) := ht
      _ ≤ (13*5) * (2*ε) := mul_le_mul
        (mul_le_mul hss hs (add_nonneg hf0 hb0) (by norm_num)) hdiff hd0 (by norm_num)
      _ = _ := by ring

/-- Finite coefficient mass controls evaluation against every bounded
test array, including cosine factors and their directional Hessian factors. -/
theorem pairing_bound (f b : I → ℝ) (B : ℝ) (hb : ∀ i, |b i| ≤ B) :
    |∑ i, f i * b i| ≤ mass f * B := by
  calc
    _ ≤ ∑ i, |f i*b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |f i| * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; rfl

end
end DiskCovering.Energy.Harmonic.HarmonicTensorBounds
