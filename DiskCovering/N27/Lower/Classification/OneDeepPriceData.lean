module

public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Pure rational rows for the complete eight-shell, one-deep prices.
These gates check density, nonnegative charges, the common eccentricity
band and strict final budget.  Continuous pointwise cells are checked by
the separate pointwise checker and are not asserted by these metadata. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepPriceData
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.Geometry.Circle.HarmonicCircleMass

def upper : ℚ := upperRadiusQ
def eccentricity : ℚ := 5 - 1 / upper
def piLower : ℚ := 314159265358979323846 / 10 ^ 20

structure Row where
  low : ℚ
  high : ℚ
  linear : ℚ
  quadratic : ℚ
  outer : ℚ
  star : ℚ
  radial : List (ℚ × ℚ)
  mixSingle : ℚ
  mixDouble : ℚ
  singleLimit : ℚ
  doubleLimit : ℚ
  outerLimit : ℚ
  singles : ℕ
  doubles : ℕ
  deriving Repr, DecidableEq

def Row.minimumPoint (r : Row) : ℚ :=
  max (-r.high) (min r.high (-r.linear / (4 * r.quadratic)))
def Row.densityMargin (r : Row) : ℚ :=
  1 - r.quadratic * r.high ^ 2 + r.linear * r.minimumPoint +
    2 * r.quadratic * r.minimumPoint ^ 2
def Row.radialMass (r : Row) : ℚ := (r.radial.map Prod.snd).sum
def Row.totalMass (r : Row) : ℚ := 1 + r.outer + r.star + r.radialMass
def Row.totalCost (r : Row) : ℚ :=
  r.singles * r.singleLimit + (2 * r.doubles) * r.doubleLimit +
    (18 - (r.singles : ℚ) - r.doubles) * r.outerLimit

def Row.check (r : Row) : Bool :=
  decide (0 ≤ r.low ∧ r.low ≤ r.high ∧ r.high ≤ eccentricity ∧
    0 < r.quadratic ∧ 0 < r.densityMargin ∧
    0 ≤ r.outer ∧ 0 ≤ r.star ∧
    0 ≤ r.mixSingle ∧ r.mixSingle ≤ 1 ∧ 0 ≤ r.mixDouble ∧ r.mixDouble ≤ 1 ∧
    r.singles + 2 * r.doubles = 8 ∧ r.singles + r.doubles ≤ 18 ∧
    0 < r.totalMass ∧ r.totalCost < piLower * r.totalMass) &&
  r.radial.all (fun z => decide (1 + eccentricity < z.1 ∧ z.1 ≤ 17 / 5 ∧ 0 ≤ z.2))

theorem Row.check_sound {r : Row} (h : r.check = true) :
    0 ≤ r.low ∧ r.low ≤ r.high ∧ r.high ≤ eccentricity ∧
      0 < r.quadratic ∧ 0 < r.densityMargin ∧
      0 ≤ r.outer ∧ 0 ≤ r.star ∧
      0 ≤ r.mixSingle ∧ r.mixSingle ≤ 1 ∧ 0 ≤ r.mixDouble ∧ r.mixDouble ≤ 1 ∧
      r.singles + 2 * r.doubles = 8 ∧ r.singles + r.doubles ≤ 18 ∧
      0 < r.totalMass ∧ r.totalCost < piLower * r.totalMass := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem Row.radial_full_sound {r : Row} (h : r.check = true) (z : ℚ × ℚ)
    (hz : z ∈ r.radial) : 1 + eccentricity < z.1 ∧ z.1 ≤ 17 / 5 ∧ 0 ≤ z.2 := by
  have ha := (Bool.and_eq_true_iff.mp h).2
  exact of_decide_eq_true ((List.all_eq_true.mp ha) z hz)

theorem Row.radial_sound {r : Row} (h : r.check = true) (z : ℚ × ℚ)
    (hz : z ∈ r.radial) : 1 + r.high < z.1 ∧ z.1 ≤ 17 / 5 ∧ 0 ≤ z.2 := by
  obtain ⟨hl, hu, hw⟩ := r.radial_full_sound h z hz
  exact ⟨by linarith [(r.check_sound h).2.2.1, hl], hu, hw⟩

theorem eccentricity_cast : (eccentricity : ℝ) = DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity := by
  norm_num [eccentricity, upper, DiskCovering.N27.Lower.Classification.OneDeepMass.eccentricity, DiskCovering.N27.Lower.Classification.OneDeepMass.outerRadius,
    upperRadius, upperRadiusQ]

theorem Row.densityMargin_cast (r : Row) :
    (r.densityMargin : ℝ) = densityMinimum r.linear r.quadratic r.high := by
  simp only [Row.densityMargin, Row.minimumPoint, densityMinimum,
    DiskCovering.Geometry.Circle.HarmonicCircleMass.minimumPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_div, Rat.cast_neg, Rat.cast_pow, Rat.cast_max, Rat.cast_min,
    Rat.cast_one, Rat.cast_ofNat]

theorem Row.density_positive {r : Row} (h : r.check = true) :
    0 < densityMinimum r.linear r.quadratic r.high := by
  rw [← r.densityMargin_cast]
  exact_mod_cast (r.check_sound h).2.2.2.2.1

theorem piLower_lt : (piLower : ℝ) < Real.pi := by
  have hpi := Real.pi_gt_d20
  norm_num [piLower] at hpi ⊢
  exact hpi

theorem Row.strict_budget {r : Row} (h : r.check = true) :
    (r.totalCost : ℝ) < Real.pi * (r.totalMass : ℝ) := by
  obtain ⟨hlow, horder, hhigh, hc, hdensity, hp, hs, hm1, hm1u,
    hm2, hm2u, hcount, howners, hmass, hbudget⟩ := r.check_sound h
  have hm : (0 : ℝ) < r.totalMass := by exact_mod_cast hmass
  have hb : (r.totalCost : ℝ) < (piLower : ℝ) * r.totalMass := by
    exact_mod_cast hbudget
  exact hb.trans (mul_lt_mul_of_pos_right piLower_lt hm)

end DiskCovering.N27.Lower.Classification.OneDeepPriceData
