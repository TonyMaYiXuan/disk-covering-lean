module

public import DiskCovering.N12.Root.RadiusData

@[expose] public section

/-! The specified radius, directly as the unique real zero of the original
37-degree integer polynomial in `(0,4/11)`.

Existence uses the intermediate value theorem.  Uniqueness is compressed to
two certified positive polynomial identities below `9/25`, and one certified
negative derivative identity on `[9/25,4/11]`. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root

open Exact.Interval.IntervalHorner

noncomputable def radiusLower : ℝ := 9/25
noncomputable def radiusUpper : ℝ := 4/11

theorem radiusLower_lt_upper : radiusLower < radiusUpper := by
  norm_num [radiusLower, radiusUpper]

theorem radius_polynomial_positive_before {x : ℝ}
    (hx : 0 ≤ x) (hxu : x ≤ radiusLower) : 0 < eval radiusCoeffs x := by
  by_cases h : x ≤ (9 : ℝ)/50
  · apply PositivePolynomial.check_sound radiusCoeffs positiveLeft positiveLeft_checked
    norm_num only [positiveLeft, Int.cast_ofNat, Int.cast_zero]
    constructor <;> linarith
  · apply PositivePolynomial.check_sound radiusCoeffs positiveMiddle positiveMiddle_checked
    norm_num only [positiveMiddle, Int.cast_ofNat]
    dsimp [radiusLower] at hxu
    constructor <;> linarith

theorem radius_derivative_negative {x : ℝ} (hx : x ∈ Set.Icc radiusLower radiusUpper) :
    eval (derivativeCoeffs radiusCoeffs) x < 0 := by
  have hp := PositivePolynomial.check_sound
    (Exact.Root.PolynomialListCertificate.scale (-1) (derivativeCoeffs radiusCoeffs))
    negativeDerivative negativeDerivative_checked (x := x) (by
      norm_num only [negativeDerivative, Int.cast_ofNat]
      dsimp [radiusLower, radiusUpper] at hx
      constructor <;> linarith [hx.1, hx.2])
  rw [PositivePolynomial.eval_scale] at hp
  norm_num only [Int.cast_neg, Int.cast_one, neg_one_mul] at hp
  linarith only [hp]

theorem radius_polynomial_strictAnti :
    StrictAntiOn (eval radiusCoeffs) (Set.Icc radiusLower radiusUpper) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc radiusLower radiusUpper)
    (continuous_eval radiusCoeffs).continuousOn
  intro x hx
  rw [(hasDerivAt_eval radiusCoeffs x).deriv]
  exact radius_derivative_negative (interior_subset hx)

theorem radius_left_positive : 0 < eval radiusCoeffs radiusLower := by
  exact radius_polynomial_positive_before (by norm_num [radiusLower]) le_rfl

theorem radius_right_negative : eval radiusCoeffs radiusUpper < 0 := by
  norm_num [radiusCoeffs, radiusUpper, eval]

theorem radius_root_exists_unique :
    ∃! r : ℝ, 0 < r ∧ r < (4 : ℝ)/11 ∧ eval radiusCoeffs r = 0 := by
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' radiusLower_lt_upper.le
    (continuous_eval radiusCoeffs).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (eval radiusCoeffs radiusUpper)
        (eval radiusCoeffs radiusLower) from
      ⟨radius_right_negative.le, radius_left_positive.le⟩)
  have hrpos : 0 < r := (by norm_num [radiusLower] : (0 : ℝ) < radiusLower).trans_le hr.1
  have hrupper : r < radiusUpper := by
    by_contra hn
    have he : r = radiusUpper := le_antisymm hr.2 (le_of_not_gt hn)
    rw [he] at hz
    have hp := radius_right_negative
    rw [hz] at hp
    exact (lt_irrefl _ hp)
  refine ⟨r, ⟨hrpos, hrupper, hz⟩, ?_⟩
  intro y hy
  have hyl : radiusLower < y := by
    by_contra hn
    have hp := radius_polynomial_positive_before hy.1.le (le_of_not_gt hn)
    rw [hy.2.2] at hp
    exact (lt_irrefl _ hp)
  have hybox : y ∈ Set.Icc radiusLower radiusUpper := ⟨hyl.le, hy.2.1.le⟩
  exact radius_polynomial_strictAnti.injOn hybox hr (hy.2.2.trans hz.symm)

noncomputable def radius : ℝ := Classical.choose radius_root_exists_unique

theorem radius_positive : 0 < radius :=
  (Classical.choose_spec radius_root_exists_unique).1.1

theorem radius_lt_four_elevenths : radius < (4 : ℝ)/11 :=
  (Classical.choose_spec radius_root_exists_unique).1.2.1

theorem radius_equation : eval radiusCoeffs radius = 0 :=
  (Classical.choose_spec radius_root_exists_unique).1.2.2

theorem radius_unique {r : ℝ} (hr : 0 < r) (hu : r < (4 : ℝ)/11)
    (hz : eval radiusCoeffs r = 0) : r = radius :=
  (Classical.choose_spec radius_root_exists_unique).2 r ⟨hr, hu, hz⟩

theorem radius_gt_lower : radiusLower < radius := by
  by_contra hn
  have hp := radius_polynomial_positive_before radius_positive.le (le_of_not_gt hn)
  rw [radius_equation] at hp
  exact (lt_irrefl _ hp)

theorem radius_in_interval : radius ∈ Set.Icc radiusLower radiusUpper :=
  ⟨radius_gt_lower.le, radius_lt_four_elevenths.le⟩

theorem radius_lt_one : radius < 1 :=
  radius_lt_four_elevenths.trans (by norm_num)

theorem radius_is_simple : eval (derivativeCoeffs radiusCoeffs) radius ≠ 0 :=
  (radius_derivative_negative radius_in_interval).ne

theorem below_radius_of_positive {x : ℝ} (hx : x ∈ Set.Icc radiusLower radiusUpper)
    (hp : 0 < eval radiusCoeffs x) : x < radius := by
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | heq
  · have hdec := radius_polynomial_strictAnti radius_in_interval hx hlt
    rw [radius_equation] at hdec
    linarith only [hp, hdec]
  · rw [← heq, radius_equation] at hp
    exact (lt_irrefl _ hp)

theorem above_radius_of_negative {x : ℝ} (hx : x ∈ Set.Icc radiusLower radiusUpper)
    (hp : eval radiusCoeffs x < 0) : radius < x := by
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | heq
  · have hdec := radius_polynomial_strictAnti hx radius_in_interval hlt
    rw [radius_equation] at hdec
    linarith only [hp, hdec]
  · rw [heq, radius_equation] at hp
    exact (lt_irrefl _ hp)

end DiskCovering.N12.Root
