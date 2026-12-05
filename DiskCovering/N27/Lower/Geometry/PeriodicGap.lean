module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

/-! A point in the middle of a long omitted interval cannot belong to
any periodically repeated cap centered in the complementary interval.
The real lifts and every integer translate are included explicitly. -/
namespace DiskCovering.PeriodicGap

theorem no_cap {period left length radius phase : ℝ}
    (hp : 0 < period) (_hr : 0 ≤ radius) (hgap : 2*radius < length)
    (hphase : left+length ≤ phase ∧ phase ≤ left+period) :
    ¬ ∃ k : ℤ, |(left+length/2)-(phase+(k : ℝ)*period)| ≤ radius := by
  rintro ⟨k,hk⟩
  have hlo := (abs_le.mp hk).1
  have hhi := (abs_le.mp hk).2
  by_cases hnonneg : 0 ≤ k
  · have hz : (0 : ℝ) ≤ k := by exact_mod_cast hnonneg
    have hm := mul_nonneg hz hp.le
    linarith [hphase.1]
  · have hz : (k : ℝ) ≤ -1 := by
      exact_mod_cast (show k ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_right hz hp.le
    linarith [hphase.2]

end DiskCovering.PeriodicGap
