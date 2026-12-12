module

public import DiskCovering.N19.Lower.Classification.Model
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N19.Lower.Classification.Model
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
Rational scalar bounds at the N19 covering radius, transported via the
soundness of `RationalTrig.checkSinTurn` to the real arcsine inequalities.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.BasicBounds
open Root (radius radius_eq_def radius_pos radius_sq)

open Classification.Model

theorem arcUpper_sin_check :
    Exact.Interval.RationalTrig.checkSinTurn (4473 / 100000) (27736 / 100000) (27737 / 100000) =
      true := by native_decide

theorem zeroCapacity_sin_check :
    Exact.Interval.RationalTrig.checkSinTurn (3 / 28) (623 / 1000) (624 / 1000) = true := by
  native_decide

noncomputable section

theorem A_pos : 0 < A := by
  exact div_pos (Real.arcsin_pos.mpr radius_pos) Real.pi_pos

theorem radius_lt_arcLower : radius < 27736 / 100000 := by
  nlinarith [radius_sq, radius_pos]

theorem radius_lt_one : radius < 1 := by
  nlinarith [radius_sq, radius_pos]

theorem A_precise : A < 8946 / 100000 := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound
    (4473 / 100000) (27736 / 100000) (27737 / 100000) arcUpper_sin_check).1
  have he : 2 * Real.pi * ((4473 / 100000 : ℚ) : ℝ) =
      Real.pi * (8946 / 100000) := by norm_num; ring
  rw [he] at hs
  norm_num at hs
  have hsin : radius < Real.sin (Real.pi * (8946 / 100000)) := by
    norm_num
    nlinarith [radius_lt_arcLower, hs]
  have harc := (Real.arcsin_lt_iff_lt_sin
    (show radius ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith [radius_pos], radius_lt_one.le⟩)
    (show Real.pi * (8946 / 100000) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)).mpr hsin
  unfold A
  exact (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith)

theorem A_lt : A < 9 / 100 := by
  linarith [A_precise]

theorem A_lt_Aplus : A < Aplus := by
  have h := A_precise
  norm_num [Aplus] at h ⊢
  exact h

theorem radius_le_two_sevenths : radius ≤ 2 / 7 := by
  nlinarith [radius_sq, radius_pos]

/-- The true radial coordinate stays in one fixed compact interval.
This uses the squared-radius equation, so it is bound to the same root as
the actual covering.  In particular no rational radius substitutes for it. -/
theorem T_bounds {a : ℝ} (ha : a ∈ Set.Icc 0 A) : 5 / 2 ≤ T a ∧ T a ≤ 7 / 2 := by
  have hangle0 : 0 ≤ Real.pi * a := mul_nonneg Real.pi_pos.le ha.1
  have hangleA : Real.pi * a ≤ Real.arcsin radius := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha.2
    nlinarith
  have hhalf : Real.pi * a < Real.pi / 2 :=
    hangleA.trans_lt (Real.arcsin_lt_pi_div_two.mpr radius_lt_one)
  have hs0 : 0 ≤ Real.sin (Real.pi * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hangle0 (by linarith [Real.pi_pos])
  have hs : Real.sin (Real.pi * a) ≤ radius := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi * a)
      (Real.arcsin_le_pi_div_two radius) hangleA
    simpa only [Real.sin_arcsin (by linarith [radius_pos] : -1 ≤ radius)
      radius_lt_one.le] using h
  have hc0 : 0 ≤ Real.cos (Real.pi * a) :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], hhalf⟩).le
  let c := Real.cos (Real.pi * a)
  let s := Real.sin (Real.pi * a)
  let q := Real.sqrt (radius ^ 2 - s ^ 2)
  have hrad : 0 ≤ radius ^ 2 - s ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ radius + s by dsimp [s]; linarith [radius_pos])
    dsimp [s] at *
    nlinarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = radius ^ 2 - s ^ 2 := Real.sq_sqrt hrad
  have hqle : q ≤ radius := by nlinarith [sq_nonneg s, radius_pos]
  have hcircle : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hgap : 1 - radius ≤ c - q := by
    have hprod := mul_nonneg (show 0 ≤ 1 - radius by linarith [radius_lt_one])
      (sub_nonneg.mpr hqle)
    have hc : 0 ≤ c := hc0
    nlinarith
  have hpositive : 0 ≤ c - q := by linarith [radius_lt_one]
  change 5 / 2 ≤ (c - q) / radius ∧ (c - q) / radius ≤ 7 / 2
  constructor
  · apply (le_div_iff₀ radius_pos).mpr
    linarith [radius_le_two_sevenths]
  · apply (div_le_iff₀ radius_pos).mpr
    have hprod := mul_nonneg hq0 hpositive
    have hsq : (c - q) ^ 2 ≤ 1 - radius ^ 2 := by nlinarith
    nlinarith [radius_sq, radius_pos]

theorem T_zero : T 0 = Real.sqrt 13 - 1 := by
  have hs : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  simp only [T, mul_zero, Real.cos_zero, Real.sin_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, Real.sqrt_sq_eq_abs, abs_of_pos radius_pos]
  rw [radius_eq_def]
  field_simp [hs.ne']

theorem F_zero : F 0 < 3 / 14 := by
  have hspos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hden : 0 < Real.sqrt 13 - 2 := by nlinarith
  have hsbound : 2 + 1000 / 623 < Real.sqrt 13 := by nlinarith
  have hratio : 1 / (Real.sqrt 13 - 2) < (623 / 1000 : ℝ) := by
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hsin := (Exact.Interval.RationalTrig.sinTurnBounds_sound
    (3 / 28) (623 / 1000) (624 / 1000) zeroCapacity_sin_check).1
  have he : 2 * Real.pi * ((3 / 28 : ℚ) : ℝ) = Real.pi * (3 / 14) := by
    norm_num; ring
  rw [he] at hsin
  norm_num at hsin
  have hnonneg : 0 ≤ 1 / (Real.sqrt 13 - 2) := le_of_lt (one_div_pos.mpr hden)
  have harg : 1 / (Real.sqrt 13 - 2) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have harc := (Real.arcsin_lt_iff_lt_sin harg
    (show Real.pi * (3 / 14) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)).mpr
        (hratio.trans_le hsin)
  unfold F
  rw [T_zero]
  have he' : Real.sqrt 13 - 1 - 1 = Real.sqrt 13 - 2 := by ring
  rw [he']
  exact (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith)

end
end DiskCovering.N19.Lower.Energy.Scalar.BasicBounds
