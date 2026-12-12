module

public import DiskCovering.N27.Lower.Classification.OneDeepPriceTail
public import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section

/-! The same radial test-circle prices pay an auxiliary physical disk at
most once.  No outer-circle fee is assigned to a nonowner. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepAuxiliary
open DiskCovering.N27.Root (upperRadius_pos upperRadius)
open DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.N27.Lower.Classification.OneDeepTail DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker

theorem beta_le_arcsin_radius {radius t : ℝ} (hr : 1 < radius) (ht : 0 < t) :
    beta radius t ≤ Real.arcsin (1 / radius) := by
  have hc := circleHalfCapacity_le_radial_arcsin
    (mul_pos upperRadius_pos ht)
    (show upperRadius < upperRadius * radius by nlinarith [upperRadius_pos])
  rw [circleHalfCapacity_symm] at hc
  have hs : beta radius t = circleHalfCapacity (upperRadius * radius) (upperRadius * t) := by
    simpa [upperRadius_pos.ne'] using beta_scale radius (upperRadius * t)
  rw [hs]
  have he : upperRadius / (upperRadius * radius) = 1 / radius := by
    field_simp [upperRadius_pos.ne']
  simpa only [he] using hc

def checkRadial : List (ℚ × ℚ) → List ℚ → Bool
  | [], [] => true
  | p :: ps, a :: as => decide (1 < p.1 ∧ 0 ≤ p.2) &&
      DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (1 / p.1) a && checkRadial ps as
  | _, _ => false

theorem checkRadial_sound {ps : List (ℚ × ℚ)} {angles : List ℚ}
    (h : checkRadial ps angles = true) {t : ℝ} (ht : 0 < t) :
    radialValue ps t ≤ (radialUpper ps angles : ℝ) := by
  induction ps generalizing angles with
  | nil => cases angles <;> simp [checkRadial, radialValue, radialUpper] at h ⊢
  | cons p ps ih =>
    cases angles with
    | nil => simp [checkRadial] at h
    | cons a as =>
      simp only [checkRadial, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp : (1 : ℝ) < p.1 := by exact_mod_cast h.1.1.1
      have hw : (0 : ℝ) ≤ p.2 := by exact_mod_cast h.1.1.2
      have ha := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound h.1.2
        (show (1 : ℝ) / p.1 ≤ ((1 / p.1 : ℚ) : ℝ) by push_cast; rfl)
      have hh := mul_le_mul_of_nonneg_left ((beta_le_arcsin_radius hp ht).trans ha) hw
      have htail := ih h.2
      simpa only [radialValue, radialUpper, List.map_cons, List.sum_cons,
        Rat.cast_add, Rat.cast_mul] using add_le_add hh htail

def check (r : Row) (angles : List ℚ) : Bool :=
  checkRadial r.radial angles && decide (radialUpper r.radial angles ≤ r.outerLimit)

theorem sound {r : Row} {angles : List ℚ} (h : check r angles = true)
    {t : ℝ} (ht : 0 < t) : radialValue r.radial t ≤ (r.outerLimit : ℝ) := by
  obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h
  exact (checkRadial_sound hc ht).trans (by exact_mod_cast
    (of_decide_eq_true hb : radialUpper r.radial angles ≤ r.outerLimit))

end DiskCovering.N27.Lower.Classification.OneDeepAuxiliary
