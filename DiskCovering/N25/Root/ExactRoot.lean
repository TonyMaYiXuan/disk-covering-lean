module

public import DiskCovering.N25.Root.Definition
public import Mathlib.Tactic

@[expose] public section

/-!
Exact radical identities and rational isolation of the 25-disk radius.
All bounds below are consequences of square identities over the reals;
no decimal approximation or external computation is a proof premise.
-/

namespace DiskCovering.N25.Root

lemma sqrt_two_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

lemma sqrt_three_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

lemma sqrt_six_sq : (Real.sqrt 6) ^ 2 = (6 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := by positivity

lemma sqrt_six_mul_sqrt_three :
    Real.sqrt 6 * Real.sqrt 3 = (3 : ℝ) * Real.sqrt 2 := by
  have hp : (Real.sqrt 6 * Real.sqrt 3) ^ 2 = (18 : ℝ) := by
    rw [mul_pow, sqrt_six_sq, sqrt_three_sq]
    norm_num
  have hfactor :
      (Real.sqrt 6 * Real.sqrt 3 - 3 * Real.sqrt 2) *
        (Real.sqrt 6 * Real.sqrt 3 + 3 * Real.sqrt 2) = 0 := by
    nlinarith [sqrt_two_sq]
  have hpos : (0 : ℝ) < Real.sqrt 6 * Real.sqrt 3 + 3 * Real.sqrt 2 := by
    positivity
  have hz := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpos)
  linarith

theorem radius_pos : 0 < radius := by
  have hlt : Real.sqrt (3 : ℝ) < Real.sqrt 6 := by
    by_contra h
    have hle : Real.sqrt (6 : ℝ) ≤ Real.sqrt 3 := le_of_not_gt h
    have hp := mul_nonneg (sub_nonneg.mpr hle)
      (add_nonneg (Real.sqrt_nonneg (3 : ℝ)) (Real.sqrt_nonneg (6 : ℝ)))
    nlinarith [sqrt_six_sq, sqrt_three_sq]
  dsimp [radius]
  linarith

theorem radius_nonneg : 0 ≤ radius := radius_pos.le

theorem radius_sq : radius ^ 2 = 1 - 2 * Real.sqrt 2 / 3 := by
  dsimp [radius]
  nlinarith [sqrt_six_sq, sqrt_three_sq, sqrt_six_mul_sqrt_three]

/-- A short rational isolating bound for the only irrational coefficient. -/
lemma sqrt_two_gt_lower :
    (1414213562373095 / 1000000000000000 : ℝ) < Real.sqrt 2 := by
  by_contra h
  have hle : Real.sqrt (2 : ℝ) ≤ 1414213562373095 / 1000000000000000 :=
    le_of_not_gt h
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show (0 : ℝ) ≤ 1414213562373095 / 1000000000000000 + Real.sqrt 2 by
      positivity)
  nlinarith [sqrt_two_sq]

lemma sqrt_two_lt_upper :
    Real.sqrt 2 < (1414213562373095049 / 1000000000000000000 : ℝ) := by
  by_contra h
  have hle : (1414213562373095049 / 1000000000000000000 : ℝ) ≤ Real.sqrt 2 :=
    le_of_not_gt h
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show (0 : ℝ) ≤ Real.sqrt 2 + 1414213562373095049 / 1000000000000000000 by
      positivity)
  nlinarith [sqrt_two_sq]

theorem radius_lt_upper :
    radius < (23914631173811 / 100000000000000 : ℝ) := by
  have hs : radius ^ 2 < (23914631173811 / 100000000000000 : ℝ) ^ 2 := by
    rw [radius_sq]
    nlinarith [sqrt_two_gt_lower]
  by_contra h
  have hle : (23914631173811 / 100000000000000 : ℝ) ≤ radius := le_of_not_gt h
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show (0 : ℝ) ≤ radius + 23914631173811 / 100000000000000 by
      linarith [radius_pos])
  nlinarith

theorem radius_gt_lower :
    (23914631173810 / 100000000000000 : ℝ) < radius := by
  have hs : (23914631173810 / 100000000000000 : ℝ)^2 < radius^2 := by
    rw [radius_sq]
    nlinarith [sqrt_two_lt_upper]
  by_contra h
  have hle : radius ≤ (23914631173810 / 100000000000000 : ℝ) := le_of_not_gt h
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show (0 : ℝ) ≤ 23914631173810 / 100000000000000 + radius by
      linarith [radius_pos])
  nlinarith

theorem radius_lt_quarter : radius < (1 / 4 : ℝ) := by
  exact radius_lt_upper.trans (by norm_num)

theorem radius_lt_one : radius < 1 := by
  linarith [radius_lt_quarter]

theorem radius_sq_lt_one : radius ^ 2 < 1 := by
  rw [radius_sq]
  nlinarith [sqrt_two_pos]

/-- The normalized radius satisfies the quartic used by the original input. -/
theorem radius_polynomial : 9 * radius ^ 4 - 18 * radius ^ 2 + 1 = 0 := by
  calc
    9 * radius ^ 4 - 18 * radius ^ 2 + 1 =
        9 * (radius ^ 2) ^ 2 - 18 * radius ^ 2 + 1 := by ring
    _ = 9 * (1 - 2 * Real.sqrt 2 / 3) ^ 2 -
        18 * (1 - 2 * Real.sqrt 2 / 3) + 1 := by rw [radius_sq]
    _ = 0 := by nlinarith [sqrt_two_sq]

/-- The quartic has only this root in the entire physically relevant
interval [0,1]. No irreducibility claim is needed for this identification. -/
theorem radius_unique {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : 9*x^4-18*x^2+1 = 0) : x = radius := by
  have hx2 : x^2 ≤ 1 := by
    have hp := mul_nonneg hx0 (sub_nonneg.mpr hx1)
    nlinarith
  have hfactor : (x^2-radius^2)*(x^2+radius^2-2) = 0 := by
    nlinarith [radius_polynomial]
  have hnegative : x^2+radius^2-2 < 0 := by linarith [radius_sq_lt_one]
  have hsq : x^2-radius^2 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right (ne_of_lt hnegative)
  have hlinear : (x-radius)*(x+radius) = 0 := by nlinarith
  have hsum : 0 < x+radius := by linarith [radius_pos]
  have hzero := (mul_eq_zero.mp hlinear).resolve_right (ne_of_gt hsum)
  linarith

/-- The scale conversion is an identity, rather than a second radius definition. -/
theorem radius_mul_scale : radius * (Real.sqrt 6 + Real.sqrt 3) = 1 := by
  dsimp [radius]
  nlinarith [sqrt_six_sq, sqrt_three_sq]

end DiskCovering.N25.Root
