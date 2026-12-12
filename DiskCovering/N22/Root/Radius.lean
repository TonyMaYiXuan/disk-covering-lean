module

public import DiskCovering.Basic
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The single radius provider for the seven-sector construction.  The radius is
defined by the expression in the offline certificate generator, not by an optimization
problem or an unproved isolation predicate.  All finite input below is rational.
-/

namespace DiskCovering.N22.Root
noncomputable section

def halfAngle : ℝ := Real.pi / 7
def cosHalf : ℝ := Real.cos halfAngle
def sinHalf : ℝ := Real.sin halfAngle
def denominator : ℝ := 32 * cosHalf ^ 4 - 8 * cosHalf ^ 2 + 1
def radius : ℝ := 1 / Real.sqrt denominator

theorem halfAngle_pos : 0 < halfAngle := by
  unfold halfAngle
  positivity

theorem halfAngle_lt_pi_div_six : halfAngle < Real.pi / 6 := by
  unfold halfAngle
  nlinarith [Real.pi_pos]

theorem cosHalf_pos : 0 < cosHalf := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> dsimp [halfAngle] <;> nlinarith [Real.pi_pos]

theorem sinHalf_pos : 0 < sinHalf := by
  apply Real.sin_pos_of_pos_of_lt_pi halfAngle_pos
  dsimp [halfAngle]
  nlinarith [Real.pi_pos]

theorem halfAngle_unit : cosHalf ^ 2 + sinHalf ^ 2 = 1 := by
  simp [cosHalf, sinHalf]

theorem cosHalf_sq_gt : (3 : ℝ) / 4 < cosHalf ^ 2 := by
  have hthree : 0 < Real.cos (3 * halfAngle) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> dsimp [halfAngle] <;> nlinarith [Real.pi_pos]
  rw [Real.cos_three_mul] at hthree
  change 0 < 4 * cosHalf ^ 3 - 3 * cosHalf at hthree
  have hc := cosHalf_pos
  by_contra! h
  have hn := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith : 4*cosHalf^2-3 ≤ 0)
  nlinarith [hn]

theorem denominator_gt_one : 1 < denominator := by
  have hc := cosHalf_sq_gt
  have hp := mul_pos (by nlinarith : (0 : ℝ) < 8*cosHalf^2)
    (by linarith : 0 < 4*cosHalf^2-1)
  dsimp [denominator]
  nlinarith [hp]

theorem denominator_pos : 0 < denominator := lt_trans (by norm_num) denominator_gt_one

theorem radius_pos : 0 < radius := by
  unfold radius
  exact one_div_pos.mpr (Real.sqrt_pos.mpr denominator_pos)

theorem radius_sq_mul_denominator : radius ^ 2 * denominator = 1 := by
  have hs := Real.sq_sqrt denominator_pos.le
  have hn : Real.sqrt denominator ≠ 0 := (Real.sqrt_pos.mpr denominator_pos).ne'
  unfold radius
  rw [div_pow]
  rw [hs]
  field_simp [denominator_pos.ne']

theorem radius_sq_lt_one : radius ^ 2 < 1 := by
  have hr := radius_pos
  have hd := denominator_gt_one
  have he := radius_sq_mul_denominator
  have hp := mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hd)
  nlinarith [hp]

theorem radius_lt_one : radius < 1 := by
  nlinarith [radius_sq_lt_one, radius_pos]

end

/-- One actual finite cosine certificate, evaluated in Lean. -/
def cosineLo : ℚ := 90096886790241912623 / 10^20
def cosineHi : ℚ := 90096886790241912624 / 10^20

theorem cosine_check :
    Exact.Interval.RationalTrig.checkCosTurn (1/14) cosineLo cosineHi = true := by
  decide +kernel

noncomputable section

theorem cosine_bounds : (cosineLo : ℝ) ≤ cosHalf ∧ cosHalf ≤ (cosineHi : ℝ) := by
  have h := Exact.Interval.RationalTrig.cosTurnBounds_sound (1/14) cosineLo cosineHi cosine_check
  have he : 2*Real.pi*((1/14 : ℚ) : ℝ) = halfAngle := by
    norm_num [halfAngle]
    ring
  simpa only [he, cosHalf] using h

private theorem denominator_mono {x y : ℝ} (hx : 1/2 ≤ x) (hxy : x ≤ y) :
    32*x^4-8*x^2+1 ≤ 32*y^4-8*y^2+1 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hsq : x^2 ≤ y^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy0 hx0)
    nlinarith [hm]
  have hx2 : 1/4 ≤ x^2 := by nlinarith
  have hm := mul_nonneg (sub_nonneg.mpr hsq)
    (by nlinarith : 0 ≤ 32*(y^2+x^2)-8)
  nlinarith [hm]

theorem radius_decimal_bounds :
    (25325145983509 : ℝ)/10^14 < radius ∧
      radius < (25325145983510 : ℝ)/10^14 := by
  have hc := cosine_bounds
  have hchalf : 1/2 ≤ cosHalf :=
    (by norm_num [cosineLo] : (1/2 : ℝ) ≤ (cosineLo : ℝ)).trans hc.1
  have hlo := denominator_mono (x := (cosineLo : ℝ)) (y := cosHalf)
    (by norm_num [cosineLo]) hc.1
  have hhi := denominator_mono (x := cosHalf) (y := (cosineHi : ℝ))
    hchalf hc.2
  change 32*(cosineLo : ℝ)^4-8*(cosineLo : ℝ)^2+1 ≤ denominator at hlo
  change denominator ≤ 32*(cosineHi : ℝ)^4-8*(cosineHi : ℝ)^2+1 at hhi
  have hsmall : ((25325145983509 : ℝ)/10^14)^2 *
      (32*(cosineHi : ℝ)^4-8*(cosineHi : ℝ)^2+1) < 1 := by
    norm_num [cosineHi]
  have hlarge : 1 < ((25325145983510 : ℝ)/10^14)^2 *
      (32*(cosineLo : ℝ)^4-8*(cosineLo : ℝ)^2+1) := by
    norm_num [cosineLo]
  have hs := mul_le_mul_of_nonneg_left hhi
    (sq_nonneg ((25325145983509 : ℝ)/10^14))
  have hl := mul_le_mul_of_nonneg_left hlo
    (sq_nonneg ((25325145983510 : ℝ)/10^14))
  have h1 : ((25325145983509 : ℝ)/10^14)^2 < radius^2 := by
    apply (mul_lt_mul_iff_left₀ denominator_pos).mp
    rw [radius_sq_mul_denominator]
    exact hs.trans_lt hsmall
  have h2 : radius^2 < ((25325145983510 : ℝ)/10^14)^2 := by
    apply (mul_lt_mul_iff_left₀ denominator_pos).mp
    rw [radius_sq_mul_denominator]
    exact hlarge.trans_le hl
  constructor <;> nlinarith [radius_pos]

theorem radius_lt_U : radius < (253251459836 : ℝ)/10^12 := by
  have h := radius_decimal_bounds.2
  linarith

end
end DiskCovering.N22.Root
