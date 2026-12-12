module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! Small-angle upper bounds obtained by exact inverse monotonicity. -/
namespace DiskCovering.Exact.Interval.InverseTrigUpper

def acosCheck (lower angle : ℚ) : Bool :=
  if 1 ≤ lower then decide (0 ≤ angle)
  else decide (0 ≤ angle ∧ angle ≤ 3 / 2) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosRadian angle (-1) lower

def asinCheck (upper angle : ℚ) : Bool :=
  decide (0 ≤ angle ∧ angle ≤ 3 / 2) &&
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian angle upper 1

theorem acos_sound {lower angle : ℚ} (h : acosCheck lower angle = true)
    {x : ℝ} (hx : (lower : ℝ) ≤ x) : Real.arccos x ≤ (angle : ℝ) := by
  unfold acosCheck at h
  split_ifs at h with hlarge
  · have hl : (1 : ℝ) ≤ lower := by exact_mod_cast hlarge
    rw [Real.arccos_of_one_le (hl.trans hx)]
    exact_mod_cast (of_decide_eq_true h : 0 ≤ angle)
  · obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
    have ha' : 0 ≤ angle ∧ angle ≤ 3 / 2 := of_decide_eq_true ha
    have hlo : (0 : ℝ) ≤ angle := by exact_mod_cast ha'.1
    have hhi : (angle : ℝ) ≤ 3 / 2 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ha'.2
    have hcos := (DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hc).2
    have hanti := Real.antitone_arccos (hcos.trans hx)
    rwa [Real.arccos_cos hlo (by linarith [Real.pi_gt_three])] at hanti

theorem asin_sound {upper angle : ℚ} (h : asinCheck upper angle = true)
    {x : ℝ} (hx : x ≤ (upper : ℝ)) : Real.arcsin x ≤ (angle : ℝ) := by
  obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
  have ha' : 0 ≤ angle ∧ angle ≤ 3 / 2 := of_decide_eq_true ha
  have hlo : (0 : ℝ) ≤ angle := by exact_mod_cast ha'.1
  have hhi : (angle : ℝ) ≤ 3 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr ha'.2
  have hsin := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hs).1
  have hmono := Real.arcsin_le_arcsin (hx.trans hsin)
  rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three])] at hmono

end DiskCovering.Exact.Interval.InverseTrigUpper
