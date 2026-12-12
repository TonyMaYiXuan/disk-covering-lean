module

public import DiskCovering.Exact.Interval.InverseTrigUpper
public import DiskCovering.Exact.Interval.Interval

@[expose] public section

/-! A whole radial interval is bounded by one proposed circle-cap angle.
The exact quadratic minimum retains its interior critical point. -/
namespace DiskCovering.Exact.Interval.QuadraticCircleCap


def quadraticMinimum (radius q lo hi : ℚ) : ℚ :=
  if radius * q ≤ lo then lo ^ 2 - 2 * radius * q * lo + radius ^ 2 - 1
  else if hi ≤ radius * q then hi ^ 2 - 2 * radius * q * hi + radius ^ 2 - 1
  else radius ^ 2 - 1 - (radius * q) ^ 2

def check (radius : ℚ) (box : Bounds) (angle : ℚ) : Bool :=
  decide (0 < radius ∧ 0 < box.lo ∧ box.lo ≤ box.hi ∧ 0 ≤ angle ∧ angle ≤ 3 / 2) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosRadian angle (-1) (DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds angle).2 &&
      decide (0 ≤ quadraticMinimum radius (DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds angle).2 box.lo box.hi)

theorem quadraticMinimum_sound {radius q lo hi : ℚ}
    (h : 0 ≤ quadraticMinimum radius q lo hi) {x : ℝ}
    (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    0 ≤ x ^ 2 - 2 * (radius : ℝ) * q * x + (radius : ℝ) ^ 2 - 1 := by
  unfold quadraticMinimum at h
  split_ifs at h with hleft hright
  · have hL : (radius : ℝ) * q ≤ lo := by exact_mod_cast hleft
    have hm : (0 : ℝ) ≤ (lo : ℝ) ^ 2 - 2 * (radius : ℝ) * q * lo +
        (radius : ℝ) ^ 2 - 1 := by exact_mod_cast h
    have hp := mul_nonneg (sub_nonneg.mpr hx.1)
      (show 0 ≤ x + lo - 2 * (radius : ℝ) * q by linarith)
    nlinarith only [hm, hp]
  · have hH : (hi : ℝ) ≤ (radius : ℝ) * q := by exact_mod_cast hright
    have hm : (0 : ℝ) ≤ (hi : ℝ) ^ 2 - 2 * (radius : ℝ) * q * hi +
        (radius : ℝ) ^ 2 - 1 := by exact_mod_cast h
    have hp := mul_nonneg (sub_nonneg.mpr hx.2)
      (show 0 ≤ 2 * (radius : ℝ) * q - x - hi by linarith)
    nlinarith only [hm, hp]
  · have hm : (0 : ℝ) ≤ (radius : ℝ) ^ 2 - 1 - ((radius : ℝ) * q) ^ 2 := by
      exact_mod_cast h
    nlinarith only [hm, sq_nonneg (x - (radius : ℝ) * q)]

theorem sound {radius angle : ℚ} {box : Bounds} (h : check radius box angle = true)
    {x : ℝ} (hx : Contains box x) :
    Real.arccos (((radius : ℝ) ^ 2 + x ^ 2 - 1) / (2 * radius * x)) ≤ (angle : ℝ) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hr, hlo, horder, ha0, ha1, hcos, hminimum⟩ := h
  have hrR : (0 : ℝ) < radius := by exact_mod_cast hr
  have hloR : (0 : ℝ) < box.lo := by exact_mod_cast hlo
  have hxR : 0 < x := hloR.trans_le hx.1
  have hq := quadraticMinimum_sound hminimum hx
  have hlower : ((DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds angle).2 : ℝ) ≤
      ((radius : ℝ) ^ 2 + x ^ 2 - 1) / (2 * radius * x) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (radius : ℝ) * x)).2
    nlinarith only [hq]
  have hc := (DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hcos).2
  have hanti := Real.antitone_arccos (hc.trans hlower)
  have ha0R : (0 : ℝ) ≤ angle := by exact_mod_cast ha0
  have ha1R : (angle : ℝ) ≤ 3 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ha1
  rwa [Real.arccos_cos ha0R (by linarith [Real.pi_gt_three])] at hanti

end DiskCovering.Exact.Interval.QuadraticCircleCap
