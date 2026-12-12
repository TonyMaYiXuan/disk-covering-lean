module

public import DiskCovering.N16.Lower.Classification.Model

@[expose] public section

/-! The independent small-cycle capacity hypothesis forces zero real winding:
the signed sum is an integral multiple of a full turn, and the supplied
strict bound rules out every nonzero multiple. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

theorem pointComplex_ne_zero_winding {p : Point} (hp : p ≠ (0,0)) :
    pointComplex p ≠ 0 := by
  intro h
  apply hp
  apply Prod.ext
  · have hx := congrArg Complex.re h
    simpa [pointComplex] using hx
  · have hy := congrArg Complex.im h
    simpa [pointComplex] using hy

theorem angle_zero_of_abs_lt_two_pi {x : ℝ}
    (hangle : (x : Real.Angle) = 0) (hsmall : |x| < 2 * Real.pi) : x = 0 := by
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp hangle
  have hn' : (n : ℝ) * (2 * Real.pi) = x := by simpa [zsmul_eq_mul] using hn
  have hpi : 0 < 2 * Real.pi := by positivity
  have hbounds := abs_lt.mp hsmall
  have hupper : (n : ℝ) < 1 := by
    by_contra hnot
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hpi.le
    nlinarith [h]
  have hlower : (-1 : ℝ) < n := by
    by_contra hnot
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hpi.le
    nlinarith [h]
  have hupperInt : n < 1 := by exact_mod_cast hupper
  have hlowerInt : -1 < n := by exact_mod_cast hlower
  have hn0 : n = 0 := by omega
  rw [hn0] at hn'
  simpa using hn'.symm

private theorem small_cycle_coe_sum_zero {k : ℕ} (s : SmallCycleInput k)
    (hk : k = 3 ∨ k = 4) :
    ((∑ i : Fin k, signedIncrement (s.point i) (s.point (next i)) : ℝ) : Real.Angle) = 0 := by
  have hstep (i : Fin k) :
      (signedIncrement (s.point i) (s.point (next i)) : Real.Angle) =
        (Complex.arg (pointComplex (s.point (next i))) : Real.Angle) -
          (Complex.arg (pointComplex (s.point i)) : Real.Angle) := by
    unfold signedIncrement
    exact Complex.arg_div_coe_angle
      (pointComplex_ne_zero_winding (s.point_nonzero (next i)))
      (pointComplex_ne_zero_winding (s.point_nonzero i))
  have hsum :
      ((∑ i : Fin k, signedIncrement (s.point i) (s.point (next i)) : ℝ) : Real.Angle) =
        ∑ i : Fin k, ((Complex.arg (pointComplex (s.point (next i))) : Real.Angle) -
          (Complex.arg (pointComplex (s.point i)) : Real.Angle)) := by
    change Real.Angle.coeHom (∑ i : Fin k, signedIncrement (s.point i) (s.point (next i))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact hstep i
  rw [hsum]
  rcases hk with h | h <;> subst k
  · simp [Fin.sum_univ_succ, next]
    abel
  · simp [Fin.sum_univ_succ, next]
    abel

/-- With `SmallCycleGoal` as an explicit parameter, every eligible actual
three- or four-cycle has exactly zero signed increment, not merely a bound. -/
theorem eligible_small_cycle_winding_zero (smallCycles : SmallCycleGoal)
    (k : ℕ) (s : SmallCycleInput k)
    (hk : k = 3 ∨ (k = 4 ∧ s.B ≤ 11)) :
    (∑ i : Fin k, signedIncrement (s.point i) (s.point (next i))) = 0 := by
  apply angle_zero_of_abs_lt_two_pi
  · exact small_cycle_coe_sum_zero s (by rcases hk with h | ⟨h, _⟩ <;> simp [h])
  · exact smallCycles k s hk

end DiskCovering.N16.Lower.Classification
