module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! A pure rational check for cosine curvature on a whole closed interval.
The two monotonic branches use Mathlib's proved bounds on pi. The crossing
branch uses the global bound -1. No sampling or oracle is used. -/

namespace DiskCovering.N12.Lower.Residual
open scoped BigOperators

def piLo : ℚ := 314159265358979323846 / 10^20
def piHi : ℚ := 314159265358979323847 / 10^20
def sumLo : ℚ := 2*piLo
def sumHi : ℚ := 2*piHi

theorem pi_bounds : (piLo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHi : ℝ) := by
  simpa only [piLo, piHi, Exact.Interval.ScalarTrigInterval.piBounds,
    Exact.Interval.Contains] using Exact.Interval.ScalarTrigInterval.pi_contains

theorem full_sum_bounds {n : ℕ} {g : Fin n → ℝ}
    (hg : ∑ i, g i = 2*Real.pi) :
    (sumLo : ℝ) ≤ ∑ i, g i ∧ (∑ i, g i) ≤ (sumHi : ℝ) := by
  have hp := pi_bounds
  rw [hg]
  constructor <;> simp only [sumLo, sumHi, Rat.cast_mul, Rat.cast_ofNat] <;> linarith

def curvatureCheck (lo hi curvature : ℚ) : Bool :=
  decide (curvature ≤ -1) ||
  (decide (0 ≤ lo ∧ hi ≤ piLo) &&
    Exact.Interval.RationalTrig.checkCosRadian hi curvature 1) ||
  (decide (piHi ≤ lo ∧ hi ≤ 2*piHi ∧ curvature ≤ 0) &&
    Exact.Interval.RationalTrig.checkCosRadian lo curvature 1)

private theorem cos_two_pi_sub (x : ℝ) :
    Real.cos (2*Real.pi-x) = Real.cos x := by
  rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  ring

theorem curvatureCheck_sound {lo hi curvature : ℚ}
    (hcheck : curvatureCheck lo hi curvature = true)
    {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) :
    (curvature : ℝ) ≤ Real.cos x := by
  have hh : curvature ≤ -1 ∨
      ((0 ≤ lo ∧ hi ≤ piLo) ∧
        Exact.Interval.RationalTrig.checkCosRadian hi curvature 1 = true) ∨
      ((piHi ≤ lo ∧ hi ≤ 2*piHi ∧ curvature ≤ 0) ∧
        Exact.Interval.RationalTrig.checkCosRadian lo curvature 1 = true) := by
    simpa only [curvatureCheck, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, or_assoc] using hcheck
  rcases hh with h | ⟨hdom,htrig⟩ | ⟨hdom,htrig⟩
  · exact (show (curvature : ℝ) ≤ -1 by exact_mod_cast h).trans
      (Real.neg_one_le_cos x)
  · have h0 : (0 : ℝ) ≤ lo := by exact_mod_cast hdom.1
    have hpi : (hi : ℝ) ≤ Real.pi :=
      (show (hi : ℝ) ≤ (piLo : ℝ) by exact_mod_cast hdom.2).trans pi_bounds.1
    have ht := (Exact.Interval.RationalTrig.cosRadianBounds_sound hi curvature 1 htrig).1
    exact ht.trans (Real.cos_le_cos_of_nonneg_of_le_pi
      (h0.trans hx.1) hpi hx.2)
  · have hl : Real.pi ≤ (lo : ℝ) := pi_bounds.2.trans
      (by exact_mod_cast hdom.1)
    have hu : (hi : ℝ) ≤ 2*(piHi : ℝ) := by exact_mod_cast hdom.2.1
    have ht := (Exact.Interval.RationalTrig.cosRadianBounds_sound lo curvature 1 htrig).1
    by_cases hfull : x ≤ 2*Real.pi
    · have hc := Real.cos_le_cos_of_nonneg_of_le_pi
        (show 0 ≤ 2*Real.pi-x by linarith)
        (show 2*Real.pi-(lo : ℝ) ≤ Real.pi by linarith)
        (show 2*Real.pi-x ≤ 2*Real.pi-(lo : ℝ) by linarith [hx.1])
      rw [cos_two_pi_sub, cos_two_pi_sub] at hc
      exact ht.trans hc
    · have hcurv : (curvature : ℝ) ≤ 0 := by exact_mod_cast hdom.2.2
      have hwidth : 2*(piHi : ℝ)-2*(piLo : ℝ) ≤ 1 := by
        norm_num [piHi,piLo]
      have habs : |x-2*Real.pi| ≤ 1 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x-2*Real.pi)]
        linarith [hx.2,pi_bounds.1]
      have hc := (Real.abs_cos_sub_cos_le x (2*Real.pi)).trans habs
      rw [Real.cos_two_pi, abs_le] at hc
      linarith [hc.1]

/-- The cosine-box representation uses minus the positive arc sum. -/
theorem curvatureCheck_negative_sound {lo hi curvature : ℚ}
    (hcheck : curvatureCheck lo hi curvature = true)
    {x : ℝ} (hx : x ∈ Set.Icc (-(hi : ℝ)) (-(lo : ℝ))) :
    (curvature : ℝ) ≤ Real.cos x := by
  have hn : -x ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
    constructor <;> linarith [hx.1,hx.2]
  simpa only [Real.cos_neg] using curvatureCheck_sound hcheck hn

end DiskCovering.N12.Lower.Residual
