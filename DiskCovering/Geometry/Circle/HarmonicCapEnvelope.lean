module

public import DiskCovering.Geometry.Circle.HarmonicCircleMass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! Continuous semantics of the one-variable positive-density cap bounds.
The coefficients may depend on another retained parameter.  Monotonicity
is checked on a whole interval of those coefficients, not just one sample. -/
namespace DiskCovering.Geometry.Circle.HarmonicCapEnvelope
open DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators
noncomputable section

theorem quadratic_le_of_endpoints {a b c lo hi y bound : ℝ}
    (ha : 0 ≤ a) (hy : y ∈ Set.Icc lo hi)
    (hlo : a * lo ^ 2 + b * lo + c ≤ bound)
    (hhi : a * hi ^ 2 + b * hi + c ≤ bound) :
    a * y ^ 2 + b * y + c ≤ bound := by
  by_cases he : lo = hi
  · have hy' : y = lo := by linarith [hy.1, hy.2]
    simpa only [hy'] using hlo
  have hgap : 0 < hi - lo := by
    have horder := hy.1.trans hy.2
    exact sub_pos.mpr (lt_of_le_of_ne horder he)
  have hconv := mul_nonneg hgap.le
    (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hy.1)) (sub_nonneg.mpr hy.2))
  have hleft := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hy.2) (sub_nonpos.mpr hlo)
  have hright := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hhi)
  by_contra! hbad
  have hpositive := mul_pos hgap (sub_pos.mpr hbad)
  nlinarith only [hconv, hleft, hright, hpositive]

theorem capMass_le_of_y_endpoints {b c t s low high y bound : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) (hy : y ∈ Set.Icc low high)
    (hlow : capMass b c t s low ≤ bound) (hhigh : capMass b c t s high ≤ bound) :
    capMass b c t s y ≤ bound := by
  let v := Real.sqrt (1 - s ^ 2 / 4)
  let a := v * c / (4 * s)
  let d := -v * (b + c * t ^ 2) / (2 * s)
  let e := Real.arccos (s / 2) + v *
    (b * (t ^ 2 - s ^ 2) / (2 * s) + c * (t ^ 2 - s ^ 2) ^ 2 / (4 * s))
  have hform (z : ℝ) : capMass b c t s z = a * z ^ 2 + d * z + e := by
    dsimp [capMass, a, d, e, v]
    field_simp [hs.ne']
    ring
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) (by positivity)
  rw [hform] at hlow hhigh ⊢
  exact quadratic_le_of_endpoints ha hy hlow hhigh

def series (a : Fin 4 → ℝ) (z s : ℝ) : ℝ :=
  a 0 + a 1 * s + a 2 * s ^ 2 + a 3 * s ^ 3 + z / s
def seriesDeriv (a : Fin 4 → ℝ) (z s : ℝ) : ℝ :=
  a 1 + 2 * a 2 * s + 3 * a 3 * s ^ 2 - z / s ^ 2
def value (a : Fin 4 → ℝ) (z s : ℝ) : ℝ :=
  Real.arccos (s / 2) + Real.sqrt (1 - s ^ 2 / 4) * series a z s

def derivativeNumerator (a : Fin 4 → ℝ) (z s : ℝ) : ℝ :=
  -4 * z + (4 * a 1 - 2) * s ^ 2 + (8 * a 2 - a 0) * s ^ 3 +
    (12 * a 3 - 2 * a 1) * s ^ 4 - 3 * a 2 * s ^ 5 - 4 * a 3 * s ^ 6

theorem series_hasDeriv (a : Fin 4 → ℝ) (z : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (series a z) (seriesDeriv a z s) s := by
  have h := ((((hasDerivAt_const s (a 0)).add ((hasDerivAt_id s).const_mul (a 1))).add
    (((hasDerivAt_id s).pow 2).const_mul (a 2))).add
      (((hasDerivAt_id s).pow 3).const_mul (a 3))).add
        (((hasDerivAt_id s).inv hs).const_mul z)
  have hf : (((((fun _ => a 0) + fun y => a 1 * id y) + fun y => a 2 * (id ^ 2) y) +
      fun y => a 3 * (id ^ 3) y) + fun y => z * id⁻¹ y) = series a z := by
    funext y
    simp [series, div_eq_mul_inv]
  rw [hf] at h
  refine h.congr_deriv ?_
  dsimp [seriesDeriv]
  norm_num
  ring

theorem derivative_identity (a : Fin 4 → ℝ) (z : ℝ) {s : ℝ} (hs : s ≠ 0) :
    derivativeNumerator a z s =
      s ^ 2 * (-2 - s * series a z s + (4 - s ^ 2) * seriesDeriv a z s) := by
  unfold derivativeNumerator series seriesDeriv
  field_simp [hs]
  ring

theorem value_hasDeriv (a : Fin 4 → ℝ) (z : ℝ) {s : ℝ}
    (hs : 0 < s) (hs2 : s < 2) :
    HasDerivAt (value a z)
      (derivativeNumerator a z s / (4 * Real.sqrt (1 - s ^ 2 / 4) * s ^ 2)) s := by
  have hrad : 0 < 1 - s ^ 2 / 4 := by nlinarith
  have hv : 0 < Real.sqrt (1 - s ^ 2 / 4) := Real.sqrt_pos.mpr hrad
  have hvSq := Real.sq_sqrt hrad.le
  have hinner : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s :=
    (hasDerivAt_id s).div_const 2
  have hacos := (Real.hasDerivAt_arccos
    (show s / 2 ≠ -1 by linarith) (show s / 2 ≠ 1 by linarith)).comp s hinner
  have hsquared : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 4) (-(2 * s / 4)) s :=
    ((((hasDerivAt_id s).pow 2).div_const 4).const_sub 1).congr_deriv (by norm_num)
  have hroot := hsquared.sqrt hrad.ne'
  have h := hacos.add (hroot.mul (series_hasDeriv a z hs.ne'))
  have hf : ((Real.arccos ∘ fun x => x / 2) + (fun y => Real.sqrt (1 - y ^ 2 / 4)) * series a z) =
      value a z := by
    funext x
    rfl
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [show (s / 2) ^ 2 = s ^ 2 / 4 by ring, derivative_identity a z hs.ne']
  field_simp [hs.ne', hv.ne']
  have hvSq' : Real.sqrt ((4 - s ^ 2) / 4) ^ 2 = (4 - s ^ 2) / 4 := by
    rw [show (4 - s ^ 2) / 4 = 1 - s ^ 2 / 4 by ring]
    exact hvSq
  rw [hvSq']
  ring

theorem value_continuousOn (a : Fin 4 → ℝ) (z : ℝ) {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (value a z) (Set.Icc lo hi) := by
  have hneq : ∀ s ∈ Set.Icc lo hi, s ≠ 0 := fun s hs => ne_of_gt (hlo.trans_le hs.1)
  unfold value series
  fun_prop (disch := exact hneq)

theorem value_monotoneOn (a : Fin 4 → ℝ) (z : ℝ) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : hi ≤ 2)
    (hderiv : ∀ s ∈ Set.Icc lo hi, 0 ≤ derivativeNumerator a z s) :
    MonotoneOn (value a z) (Set.Icc lo hi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc lo hi)
    (value_continuousOn a z hlo)
  · intro s hs
    have hs' : s ∈ Set.Ioo lo hi := by simpa only [interior_Icc] using hs
    exact (value_hasDeriv a z (hlo.trans hs'.1) (hs'.2.trans_le hhi)).hasDerivWithinAt
  · intro s hs
    have hs' := interior_subset hs
    exact div_nonneg (hderiv s hs') (by positivity)

theorem value_antitoneOn (a : Fin 4 → ℝ) (z : ℝ) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : hi ≤ 2)
    (hderiv : ∀ s ∈ Set.Icc lo hi, derivativeNumerator a z s ≤ 0) :
    AntitoneOn (value a z) (Set.Icc lo hi) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc lo hi)
    (value_continuousOn a z hlo)
  · intro s hs
    have hs' : s ∈ Set.Ioo lo hi := by simpa only [interior_Icc] using hs
    exact (value_hasDeriv a z (hlo.trans hs'.1) (hs'.2.trans_le hhi)).hasDerivWithinAt
  · intro s hs
    have hs' := interior_subset hs
    exact div_nonpos_of_nonpos_of_nonneg (hderiv s hs') (by positivity)

theorem lower_y_formula (b c t : ℝ) {s : ℝ} (hs : s ≠ 0) :
    capMass b c t s ((t - s) ^ 2) =
      value ![b * t, c * t ^ 2 / 2 - b, -c * t, c / 2] 0 s := by
  simp only [capMass, value, series, Matrix.cons_val, zero_div, add_zero]
  congr 1
  congr 1
  field_simp [hs]
  ring

theorem fixed_y_formula (b c t x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    capMass b c t s (x ^ 2) =
      value ![0, -(b + c * t ^ 2) / 2, 0, c / 4]
        ((t ^ 2 - x ^ 2) * (2 * b + c * (t ^ 2 - x ^ 2)) / 4) s := by
  simp only [capMass, value, series, Matrix.cons_val, zero_mul, zero_add, add_zero]
  congr 1
  congr 1
  field_simp [hs]
  ring

end
end DiskCovering.Geometry.Circle.HarmonicCapEnvelope
