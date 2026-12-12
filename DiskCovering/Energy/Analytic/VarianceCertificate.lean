module

public import DiskCovering.Energy.Harmonic.HarmonicFlow

@[expose] public section

/-! Positive normalized weights and a nonnegative target-variance gap already
exclude the zero-length test flow. No graph connectivity certificate is needed. -/

namespace DiskCovering.Energy.Analytic
open DiskCovering.Energy.Harmonic (targetVarianceGap weightedRodLength weightedRodLength_nonneg)
open DiskCovering.Energy.Graph (weightedEnergy)
open Geometry.Basic (length length_nonneg length_sq vsub)

open scoped BigOperators

theorem weightedRodLength_pos_of_variance_gap {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point)
    {r c : ℝ} (hr : 0 < r) (hc : c < 1)
    (hw : ∀ e, 0 < w e) (hsum : ∑ e, w e = 1)
    (hgap : 0 ≤ targetVarianceGap edges w a r c) :
    0 < weightedRodLength edges w a := by
  classical
  by_contra h
  have hzero : weightedRodLength edges w a = 0 :=
    le_antisymm (le_of_not_gt h)
      (weightedRodLength_nonneg edges w a (fun e => (hw e).le))
  have hlength (e : E) : length (vsub (a (edges e).1) (a (edges e).2)) = 0 := by
    have hterm : w e * length (vsub (a (edges e).1) (a (edges e).2)) ≤ 0 := by
      calc
        _ ≤ weightedRodLength edges w a := Finset.single_le_sum
          (fun j _ => mul_nonneg (hw j).le (length_nonneg _)) (Finset.mem_univ e)
        _ = 0 := hzero
    have hle : length (vsub (a (edges e).1) (a (edges e).2)) ≤ 0 := by
      by_contra hpos
      exact (not_lt_of_ge hterm) (mul_pos (hw e) (lt_of_not_ge hpos))
    exact le_antisymm hle (length_nonneg _)
  have hsquared (e : E) : sqDist (a (edges e).1) (a (edges e).2) = 0 := by
    calc
      _ = (length (vsub (a (edges e).1) (a (edges e).2)))^2 :=
        (length_sq _).symm
      _ = 0 := by rw [hlength]; norm_num
  have hformula : targetVarianceGap edges w a r c = (c - 1) * r^2 := by
    simp only [targetVarianceGap, weightedEnergy, hsquared, mul_zero,
      Finset.sum_const_zero, zero_sub, neg_sq, ← Finset.sum_mul, hsum, one_mul]
    field_simp [hr.ne'];
    ring
  have hnegative : (c - 1) * r^2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hc) (sq_pos_of_pos hr)
  rw [hformula] at hgap
  exact (not_lt_of_ge hgap) hnegative

end DiskCovering.Energy.Analytic
