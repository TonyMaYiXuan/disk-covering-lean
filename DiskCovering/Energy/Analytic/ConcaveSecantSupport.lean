module

public import DiskCovering.Exact.Interval.Interval
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Tactic

@[expose] public section

/-! Three enclosed function values certify a support line on an entire
concavity domain. The proof uses secants directly; differentiability of the
capacity function at the checkpoint is unnecessary. This is a semantic
theorem, not a replacement of concavity by three-point sampling. -/

namespace DiskCovering.Energy.Analytic.ConcaveSecantSupport

open Exact.Interval

theorem three_point {S : Set ℝ} {H : ℝ → ℝ}
    (hconc : ConcaveOn ℝ S H) {a b c : ℝ}
    (ha : a ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    (c - b) * H a + (b - a) * H c ≤ (c - a) * H b := by
  have hd : 0 < c - a := by linarith
  have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by
    field_simp [ne_of_gt hd]
    ring
  have hpoint : ((c - b) / (c - a)) * a +
      ((b - a) / (c - a)) * c = b := by
    field_simp [ne_of_gt hd]
    ring
  have h := hconc.2 ha hc
    (div_nonneg (by linarith) hd.le)
    (div_nonneg (by linarith) hd.le) hsum
  simp only [smul_eq_mul] at h
  rw [hpoint] at h
  have hh := mul_le_mul_of_nonneg_left h hd.le
  have heq : (c - a) *
      ((c - b) / (c - a) * H a + (b - a) / (c - a) * H c) =
      (c - b) * H a + (b - a) * H c := by
    field_simp [ne_of_gt hd]
  rwa [heq] at hh

theorem left_upper {S : Set ℝ} {H : ℝ → ℝ}
    (hconc : ConcaveOn ℝ S H) {x a h afterLo centerHi : ℝ}
    (hx : x ∈ S) (ha : a + h ∈ S) (hh : 0 < h) (hxa : x ≤ a)
    (hcenter : H a ≤ centerHi) (hafter : afterLo ≤ H (a + h)) :
    H x ≤ centerHi + ((afterLo - centerHi) / h) * (x - a) := by
  by_cases he : x = a
  · subst x
    simpa using hcenter
  have hlt : x < a := lt_of_le_of_ne hxa he
  have hc := three_point hconc hx ha hlt (by linarith : a < a + h)
  have h1 := mul_le_mul_of_nonneg_left hcenter
    (by linarith : 0 ≤ a + h - x)
  have h2 := mul_le_mul_of_nonneg_left hafter (sub_nonneg.mpr hxa)
  have hb : h * H x ≤ h * centerHi + (afterLo - centerHi) * (x - a) := by
    nlinarith
  have heq : h * (centerHi + (afterLo - centerHi) / h * (x - a)) =
      h * centerHi + (afterLo - centerHi) * (x - a) := by
    field_simp [ne_of_gt hh]
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [heq]
  exact hb

theorem right_upper {S : Set ℝ} {H : ℝ → ℝ}
    (hconc : ConcaveOn ℝ S H) {x a h beforeLo centerHi : ℝ}
    (hx : x ∈ S) (ha : a - h ∈ S) (hh : 0 < h) (hax : a ≤ x)
    (hcenter : H a ≤ centerHi) (hbefore : beforeLo ≤ H (a - h)) :
    H x ≤ centerHi + ((centerHi - beforeLo) / h) * (x - a) := by
  by_cases he : a = x
  · subst x
    simpa using hcenter
  have hlt : a < x := lt_of_le_of_ne hax he
  have hc := three_point hconc ha hx (by linarith : a - h < a) hlt
  have h1 := mul_le_mul_of_nonneg_left hcenter
    (by linarith : 0 ≤ x - (a - h))
  have h2 := mul_le_mul_of_nonneg_left hbefore (sub_nonneg.mpr hax)
  have hb : h * H x ≤ h * centerHi + (centerHi - beforeLo) * (x - a) := by
    nlinarith
  have heq : h * (centerHi + (centerHi - beforeLo) / h * (x - a)) =
      h * centerHi + (centerHi - beforeLo) * (x - a) := by
    field_simp [ne_of_gt hh]
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [heq]
  exact hb

theorem affine_upper {c lo x hi E : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hlo : c * lo ≤ E) (hhi : c * hi ≤ E) : c * x ≤ E := by
  by_cases hc : 0 ≤ c
  · exact (mul_le_mul_of_nonneg_left hxhi hc).trans hhi
  · exact (mul_le_mul_of_nonpos_left hxlo (le_of_not_ge hc)).trans hlo

structure Certificate where
  domainUpper : ℚ
  point : ℚ
  step : ℚ
  price : ℚ
  intercept : ℚ
  before : Bounds
  center : Bounds
  after : Bounds
  error : ℚ
  deriving Repr

def lowerSlope (C : Certificate) : ℚ := (C.after.lo - C.center.hi) / C.step
def upperSlope (C : Certificate) : ℚ := (C.center.hi - C.before.lo) / C.step

def Valid (C : Certificate) : Prop :=
  0 < C.step ∧ C.step < C.point ∧ C.point + C.step < C.domainUpper ∧
  0 ≤ C.price ∧ 0 ≤ C.error ∧
  (lowerSlope C + C.price) * (-C.point) ≤ C.error ∧
  (lowerSlope C + C.price) * (C.domainUpper - C.point) ≤ C.error ∧
  (upperSlope C + C.price) * (-C.point) ≤ C.error ∧
  (upperSlope C + C.price) * (C.domainUpper - C.point) ≤ C.error ∧
  C.center.hi + C.price * C.point + C.error < C.intercept

instance (C : Certificate) : Decidable (Valid C) := by
  unfold Valid
  infer_instance

def check (C : Certificate) : Bool := decide (Valid C)

theorem sound (C : Certificate) (hcheck : check C = true)
    {S : Set ℝ} {H : ℝ → ℝ} (hconc : ConcaveOn ℝ S H)
    (hbefore : (C.point : ℝ) - (C.step : ℝ) ∈ S)
    (hafter : (C.point : ℝ) + (C.step : ℝ) ∈ S)
    (hvbefore : Contains C.before (H ((C.point : ℝ) - (C.step : ℝ))))
    (hvcenter : Contains C.center (H (C.point : ℝ)))
    (hvafter : Contains C.after (H ((C.point : ℝ) + (C.step : ℝ))))
    {x : ℝ} (hx : x ∈ S) (hx0 : 0 ≤ x) (hxA : x ≤ (C.domainUpper : ℝ)) :
    H x + (C.price : ℝ) * x < (C.intercept : ℝ) := by
  have hv : Valid C := of_decide_eq_true hcheck
  obtain ⟨hh, _ha, _hA, _hp, _he, hll, hlh, hul, huh, hstrict⟩ := hv
  dsimp [lowerSlope] at hll hlh
  dsimp [upperSlope] at hul huh
  have hhR : (0 : ℝ) < (C.step : ℝ) := by exact_mod_cast hh
  have hstrictR : (C.center.hi : ℝ) + (C.price : ℝ) * (C.point : ℝ) +
      (C.error : ℝ) < (C.intercept : ℝ) := by exact_mod_cast hstrict
  have hleftLo : (((C.after.lo : ℝ) - (C.center.hi : ℝ)) / (C.step : ℝ) +
      (C.price : ℝ)) * (-(C.point : ℝ)) ≤ (C.error : ℝ) := by
    exact_mod_cast hll
  have hleftHi : (((C.after.lo : ℝ) - (C.center.hi : ℝ)) / (C.step : ℝ) +
      (C.price : ℝ)) * ((C.domainUpper : ℝ) - (C.point : ℝ)) ≤ (C.error : ℝ) := by
    exact_mod_cast hlh
  have hrightLo : (((C.center.hi : ℝ) - (C.before.lo : ℝ)) / (C.step : ℝ) +
      (C.price : ℝ)) * (-(C.point : ℝ)) ≤ (C.error : ℝ) := by
    exact_mod_cast hul
  have hrightHi : (((C.center.hi : ℝ) - (C.before.lo : ℝ)) / (C.step : ℝ) +
      (C.price : ℝ)) * ((C.domainUpper : ℝ) - (C.point : ℝ)) ≤ (C.error : ℝ) := by
    exact_mod_cast huh
  rcases le_total x (C.point : ℝ) with hleft | hright
  · have hu := left_upper hconc hx hafter hhR hleft hvcenter.2 hvafter.1
    have he := affine_upper (by linarith : -(C.point : ℝ) ≤ x - (C.point : ℝ))
      (by linarith : x - (C.point : ℝ) ≤ (C.domainUpper : ℝ) - (C.point : ℝ))
      hleftLo hleftHi
    nlinarith
  · have hu := right_upper hconc hx hbefore hhR hright hvcenter.2 hvbefore.1
    have he := affine_upper (by linarith : -(C.point : ℝ) ≤ x - (C.point : ℝ))
      (by linarith : x - (C.point : ℝ) ≤ (C.domainUpper : ℝ) - (C.point : ℝ))
      hrightLo hrightHi
    nlinarith

end DiskCovering.Energy.Analytic.ConcaveSecantSupport
