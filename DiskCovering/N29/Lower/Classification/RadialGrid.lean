module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.RadialGrid

/-- Closed cells of unit width cover the radial coordinate through the
right endpoint of the last cell. -/
theorem exists_cell (n : ℕ) {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ (n : ℝ) + 1) :
    ∃ k : ℕ, k ≤ n ∧ (k : ℝ) ≤ z ∧ z ≤ (k : ℝ) + 1 := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa using lo, hi⟩
  | succ n ih =>
    by_cases h : z ≤ (n : ℝ) + 1
    · obtain ⟨k, hk, a, b⟩ := ih h
      exact ⟨k, hk.trans (Nat.le_succ n), a, b⟩
    · refine ⟨n+1, le_rfl, ?_, hi⟩
      simpa only [Nat.cast_succ] using (le_of_lt (lt_of_not_ge h))

end DiskCovering.N29.Lower.Classification.RadialGrid
