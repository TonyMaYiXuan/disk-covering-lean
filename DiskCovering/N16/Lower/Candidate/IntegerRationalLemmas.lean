module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N16.Candidate.IntegerRationalLemmas

open scoped BigOperators

lemma sum_abs_int_div {α : Type*} [Fintype α]
    (f : α → Int) {q : ℚ} (hq : 0 < q) :
    ∑ j, |(f j : ℚ) / q| =
      ((∑ j, Int.natAbs (f j) : Nat) : ℚ) / q := by
  calc
    ∑ j, |(f j : ℚ) / q| =
        ∑ j, (Int.natAbs (f j) : ℚ) / q := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_div, abs_of_pos hq]
      rw [← Int.cast_abs]
      rw [← Nat.cast_natAbs]
    _ = ((∑ j, Int.natAbs (f j) : Nat) : ℚ) / q := by
      rw [← Finset.sum_div]
      simp


end DiskCovering.N16.Candidate.IntegerRationalLemmas
