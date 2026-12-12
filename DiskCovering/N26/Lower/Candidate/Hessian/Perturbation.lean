module

public import DiskCovering.N26.Lower.Candidate.Hessian.Domain

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Harmonic.HarmonicTensorBounds
open Energy.Harmonic.HarmonicFourier (RawMode rawFrequencyReal raw_second_error)
noncomputable section

/-- A single edge response is rounded in row ℓ¹. The fourth-tensor
    perturbation telescopes once for each of the four physical factors. -/
theorem rowErrors (d q : Anchor → ℝ) {a ε : ℝ} (ha : mass q = a)
    (hε : mass (d-q) ≤ ε) :
    mass (quadratic d-quadratic q) ≤ (a+ε)^2-a^2 ∧
    mass (quartic d-quartic q) ≤ (a+ε)^4-a^4 := by
  have hε0 := (mass_nonneg (d-q)).trans hε
  have ha0 := mass_nonneg q
  have hd : mass d ≤ a+ε := by linarith [mass_le_mass_sub_add d q]
  have hA : 0 ≤ a+ε := (mass_nonneg d).trans hd
  have hA2 := pow_le_pow_left₀ (mass_nonneg d) hd 2
  have hB : mass d+mass q ≤ (a+ε)+a := by linarith
  have hB0 : 0 ≤ (a+ε)+a := by linarith
  have hlinear := mul_le_mul hB hε (mass_nonneg _) hB0
  have hsumSq : (mass d)^2+(mass q)^2 ≤ (a+ε)^2+a^2 := by rw [ha]; linarith
  constructor
  · have hh := (quadratic_error d q).trans hlinear
    nlinarith only [hh]
  · have hz := mul_le_mul hsumSq hlinear
      (mul_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (mass_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hh := quartic_error d q
    nlinarith only [hh,hz]

private theorem weightedRows {I : Type*} [Fintype I] (w p : Rod → ℝ)
    (f g : Rod → I → ℝ) (hp : ∀ e, 0 ≤ p e) :
    mass (weighted w f-weighted p g) ≤
    ∑ e, (|w e-p e| * mass (f e) + p e*mass (f e-g e)) := by
  have split : weighted w f-weighted p g = weighted (w-p) f + weighted p (fun e => f e-g e) := by
    funext j
    simp only [weighted,Pi.sub_apply,Pi.add_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [split,Finset.sum_add_distrib]
  have h := add_le_add (mass_weighted (w-p) f) (mass_weighted p (fun e => f e-g e))
  simpa only [Pi.sub_apply,abs_of_nonneg (hp _)] using (mass_add_le _ _).trans h

theorem meanError (w p : Rod → ℝ) (D Q : Rod → Anchor → ℝ)
    (a ε b : Rod → ℝ) (hp : ∀ e, 0 ≤ p e) (ha : ∀ e, mass (Q e)=a e)
    (he : ∀ e, mass (D e-Q e) ≤ ε e) (hb : ∀ e, |w e-p e| ≤ b e) :
    mass (quadraticMoment w D-quadraticMoment p Q) ≤
      (∑ e, (b e*(a e+ε e)^2 + p e*((a e+ε e)^2-(a e)^2))) ∧
    mass (quarticMoment w D-quarticMoment p Q) ≤
      (∑ e, (b e*(a e+ε e)^4 + p e*((a e+ε e)^4-(a e)^4))) := by
  have hd (e) : mass (D e) ≤ a e+ε e := by
    have hh := mass_le_mass_sub_add (D e) (Q e)
    linarith [ha e,he e]
  have row := fun e => rowErrors (D e) (Q e) (ha e) (he e)
  constructor
  · apply (weightedRows w p (fun e => quadratic (D e)) (fun e => quadratic (Q e)) hp).trans
    apply Finset.sum_le_sum
    intro e _
    rw [mass_quadratic]
    exact add_le_add (mul_le_mul (hb e) (pow_le_pow_left₀ (mass_nonneg _) (hd e) 2)
      (sq_nonneg _) ((abs_nonneg _).trans (hb e)))
      (mul_le_mul_of_nonneg_left (row e).1 (hp e))
  · apply (weightedRows w p (fun e => quartic (D e)) (fun e => quartic (Q e)) hp).trans
    apply Finset.sum_le_sum
    intro e _
    rw [mass_quartic]
    exact add_le_add (mul_le_mul (hb e) (pow_le_pow_left₀ (mass_nonneg _) (hd e) 4)
      (by positivity) ((abs_nonneg _).trans (hb e)))
      (mul_le_mul_of_nonneg_left (row e).2 (hp e))

/-- The two kind-specific Hessian factors are 2 and 8, including repeated
    coordinates of a fourth-order tensor. -/
private theorem pair_direction_bound (h : Anchor → ℝ) (i j : Anchor) :
    (h i-h j)^2 ≤ 2*(∑ k, h k^2) := by
  by_cases he : i=j
  · subst j
    simp [Finset.sum_nonneg (fun k (_ : k ∈ (Finset.univ : Finset Anchor)) => sq_nonneg (h k))]
  · have hs : h i^2+h j^2 ≤ ∑ k, h k^2 := by
      have bound := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i,j} : Finset Anchor))
        (t := Finset.univ) (f := fun k => h k^2) (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
      simpa [he] using bound
    nlinarith only [hs,sq_nonneg (h i+h j)]

private theorem fourth_direction_bound (h : Anchor → ℝ) (i j k l : Anchor) :
    ((h i-h j)+(h k-h l))^2 ≤ 8*(∑ a, h a^2) := by
  nlinarith only [pair_direction_bound h i j,pair_direction_bound h k l,
    sq_nonneg ((h i-h j)-(h k-h l))]

private def test (θ h : Anchor → ℝ) (m : RawMode 16) : ℝ :=
  -Real.cos (Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal m) θ) *
    (Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal m) h)^2

private theorem termBound (θ h : Anchor → ℝ) (m : RawMode 16) :
    |test θ h m| ≤ match m with
      | .inl _ => 2*(∑ a, h a^2)
      | .inr _ => 8*(∑ a, h a^2) := by
  unfold test
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal m) h))]
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _))
  rcases m with p|p
  · rw [Energy.Harmonic.HarmonicFourier.raw_phase_pair]
    exact pair_direction_bound _ _ _
  · rw [Energy.Harmonic.HarmonicFourier.raw_phase_fourth]
    exact fourth_direction_bound _ _ _ _ _

/-- Transfers arbitrary true and rounded tensors at the actual coefficient
    1/7; the proposal radius t enters only through its own multiplier. -/
theorem secondError (w p : Rod → ℝ) (D Q : Rod → Anchor → ℝ) (s t : ℝ)
    (θ h : Anchor → ℝ) :
    |Energy.Analytic.CosinePolynomial.second rawFrequencyReal (moments w D s) θ h -
      Energy.Analytic.CosinePolynomial.second rawFrequencyReal (moments p Q t) θ h| ≤
      (2*(5/7 : ℝ)*mass (quadraticMoment w D-quadraticMoment p Q) +
        8*mass (((1/7 : ℝ)/s) • quarticMoment w D-((1/7 : ℝ)/t) • quarticMoment p Q))*
        (∑ j, h j^2) := by
  let F := quadraticMoment w D-quadraticMoment p Q
  let G := ((1/7 : ℝ)/s) • quarticMoment w D-((1/7 : ℝ)/t) • quarticMoment p Q
  let u := ∑ j, h j^2
  have id : Energy.Analytic.CosinePolynomial.second rawFrequencyReal (moments w D s) θ h -
      Energy.Analytic.CosinePolynomial.second rawFrequencyReal (moments p Q t) θ h =
      (5/7 : ℝ)*(∑ j, F j * test θ h (.inl j)) + (∑ j, G j * test θ h (.inr j)) := by
    unfold Energy.Analytic.CosinePolynomial.second
    rw [← Finset.sum_sub_distrib,Fintype.sum_sum_type,Finset.mul_sum]
    apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j _ <;>
      dsimp [F,G,test,moments] <;> ring
  have h₁ := pairing_bound F (fun j => test θ h (.inl j)) (2*u) (fun j => termBound θ h (.inl j))
  have h₂ := pairing_bound G (fun j => test θ h (.inr j)) (8*u) (fun j => termBound θ h (.inr j))
  rw [id]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5/7)]
  calc
    _ ≤ (5/7 : ℝ)*(mass F*(2*u)) + mass G*(8*u) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
    _ = _ := by change _=(2*(5/7 : ℝ)*mass F+8*mass G)*u; ring

end
end DiskCovering.N26.Lower.Candidate.Hessian
