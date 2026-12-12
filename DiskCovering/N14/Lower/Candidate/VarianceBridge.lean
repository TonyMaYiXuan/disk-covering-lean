module

public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis

@[expose] public section

/-! The one-sixth target variance on the full squared-rod range X ≤ 2r².
The final strict inequality uses weightedRodLength_pos_of_targetVarianceGap;
no distinct-anchor or nonzero-rod premise is added. -/

namespace DiskCovering.N14.Lower.Candidate
open Energy.Harmonic (harmonic_variance_lower_bound targetVarianceGap weightedRodLength_pos_of_targetVarianceGap)
open Energy.Graph (divergence weightedEnergy weightedForce)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open scoped BigOperators
noncomputable section

theorem n14_variance_one_sixth_condition {x r : ℝ}
    (hx : 0 ≤ x) (hr : 0 < r) (hrod : x^2 ≤ 2*r^2) :
    (1/6:ℝ)*(x+r)^2 ≤ r^2 := by
  have hb : x ≤ (3/2:ℝ)*r := by
    by_contra hn
    have hg : (3/2:ℝ)*r < x := lt_of_not_ge hn
    have hprod : 0 < (x-(3/2:ℝ)*r)*(x+(3/2:ℝ)*r) :=
      mul_pos (sub_pos.mpr hg) (by positivity)
    nlinarith [sq_pos_of_pos hr]
  have hp := mul_le_mul_of_nonneg_left hb (le_of_lt hr)
  nlinarith [sq_nonneg r]

noncomputable def n14ExpandedPhi {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) (r : ℝ) : ℝ :=
  (2/3:ℝ)*weightedEnergy edges w a + (1/(6*r^2)) *
    (∑ e, w e*(sqDist (a (edges e).1) (a (edges e).2))^2) - (5/6:ℝ)*r^2

theorem n14ExpandedPhi_eq_targetVarianceGap {E V : Type*} [Fintype E]
    (edges : E → V × V) (w : E → ℝ) (a : V → Point) {r : ℝ}
    (hr : 0 < r) (hsum : ∑ e, w e = 1) :
    n14ExpandedPhi edges w a r = targetVarianceGap edges w a r (1/6) := by
  have hv : (∑ e, w e*(sqDist (a (edges e).1) (a (edges e).2)-r^2)^2) =
      (∑ e, w e*(sqDist (a (edges e).1) (a (edges e).2))^2) -
      2*r^2*weightedEnergy edges w a + r^4 := by
    calc
      _ = ∑ e, (w e*(sqDist (a (edges e).1) (a (edges e).2))^2 -
        (2*r^2)*(w e*sqDist (a (edges e).1) (a (edges e).2)) + r^4*w e) := by
          apply Finset.sum_congr rfl
          intro e _
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]
          rfl
  unfold n14ExpandedPhi targetVarianceGap
  rw [hv]
  field_simp [hr.ne']
  ring

/-- No independent positive-length or distinct-anchor premise is required. -/
theorem n14_variance_lower_bound {E V : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    (edges : E → V × V) (w : E → ℝ) (a z : V → Point) (anchors : Finset V)
    {r ρ : ℝ} (hr : 0 < r) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hanchors : ∀ v ∈ anchors, a v = z v)
    (hfree : ∀ v ∉ anchors, divergence (fun e => (edges e).1)
      (fun e => (edges e).2) (weightedForce edges w a) v = (0,0))
    (hsq : ∀ e, sqDist (a (edges e).1) (a (edges e).2) ≤ 2*r^2)
    (hphi : 0 ≤ n14ExpandedPhi edges w a r)
    (hrods : ∀ e, length (vsub (z (edges e).1) (z (edges e).2)) ≤ ρ) : r ≤ ρ := by
  have hgap : 0 ≤ targetVarianceGap edges w a r (1/6) := by
    rw [← n14ExpandedPhi_eq_targetVarianceGap edges w a hr hsum]
    exact hphi
  have hp := weightedRodLength_pos_of_targetVarianceGap edges w a
    hr (show (1/6:ℝ) < 1 by norm_num) hw hsum hgap
  have hc (e : E) : (1/6:ℝ)*
      (length (vsub (a (edges e).1) (a (edges e).2))+r)^2 ≤ r^2 := by
    apply n14_variance_one_sixth_condition (length_nonneg _) hr
    have hl : length (vsub (a (edges e).1) (a (edges e).2))^2 =
        sqDist (a (edges e).1) (a (edges e).2) := by
      simpa [sqNorm, vsub, sqDist] using length_sq (vsub (a (edges e).1) (a (edges e).2))
    rw [hl]
    exact hsq e
  exact harmonic_variance_lower_bound edges w a z anchors hr hw hsum
    hanchors hfree hc hgap hp hrods

end
end DiskCovering.N14.Lower.Candidate
