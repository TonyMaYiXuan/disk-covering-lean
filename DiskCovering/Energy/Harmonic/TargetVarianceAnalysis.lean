module

public import DiskCovering.Energy.Harmonic.HarmonicFlow

@[expose] public section

namespace DiskCovering.Energy.Harmonic
open DiskCovering.Energy.Graph (weightedEnergy)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open scoped BigOperators

/-- At exact equal contacts, the strengthened function is exactly zero. -/
theorem targetVarianceGap_zero_of_contacts {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) (r c : ℝ)
    (hsum : ∑ e, w e = 1)
    (hcontact : ∀ e, sqDist (a (edges e).1) (a (edges e).2) = r^2) :
    targetVarianceGap edges w a r c = 0 := by
  simp [targetVarianceGap, weightedEnergy, hcontact, ← Finset.sum_mul, hsum]

/-- Nonnegativity of the strengthened function already rules out zero
weighted rod length when `c < 1`. Thus positivity needs no extra graph
connectivity or distinct-anchor hypothesis. -/
theorem weightedRodLength_pos_of_targetVarianceGap
    {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) {r c : ℝ}
    (hr : 0 < r) (hc : c < 1) (hw : ∀ e, 0 ≤ w e)
    (hsum : ∑ e, w e = 1)
    (hgap : 0 ≤ targetVarianceGap edges w a r c) :
    0 < weightedRodLength edges w a := by
  classical
  have hnonneg := weightedRodLength_nonneg edges w a hw
  by_contra hn
  have hz : weightedRodLength edges w a = 0 := le_antisymm (le_of_not_gt hn) hnonneg
  have hterms : ∀ e, w e * length (vsub (a (edges e).1) (a (edges e).2)) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e (_ : e ∈ Finset.univ) => mul_nonneg (hw e) (length_nonneg _))).mp hz
    exact fun e => h e (Finset.mem_univ _)
  have hlength (e : E) : length (vsub (a (edges e).1) (a (edges e).2))^2 =
      sqDist (a (edges e).1) (a (edges e).2) := by
    simpa [sqNorm, vsub, sqDist] using length_sq (vsub (a (edges e).1) (a (edges e).2))
  have he (e : E) : w e * sqDist (a (edges e).1) (a (edges e).2) = 0 := by
    rw [← hlength e, pow_two, ← mul_assoc, hterms e, zero_mul]
  have hv (e : E) :
      w e * (sqDist (a (edges e).1) (a (edges e).2) - r^2)^2 = w e * r^4 := by
    rcases mul_eq_zero.mp (hterms e) with hw0 | hx0
    · simp [hw0]
    · rw [← hlength e, hx0]
      ring
  have henergy : weightedEnergy edges w a = 0 := by simp [weightedEnergy, he]
  have hvariance : (∑ e, w e *
      (sqDist (a (edges e).1) (a (edges e).2) - r^2)^2) = r^4 := by
    simp_rw [hv]
    rw [← Finset.sum_mul, hsum, one_mul]
  have hformula : targetVarianceGap edges w a r c = (c - 1) * r^2 := by
    unfold targetVarianceGap
    rw [henergy, hvariance]
    field_simp [hr.ne']
    ring
  rw [hformula] at hgap
  have hnegative := mul_neg_of_neg_of_pos (sub_neg.mpr hc) (sq_pos_of_pos hr)
  exact (not_lt_of_ge hgap) hnegative

end DiskCovering.Energy.Harmonic
