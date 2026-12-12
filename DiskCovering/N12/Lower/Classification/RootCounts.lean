module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section
/-! The exact rooted-boundary-face deletion recurrence in the original
counting input.  This file verifies its arithmetic; the geometric deletion
bijection is a separate obligation and is not silently identified with this
recursive definition. -/

namespace DiskCovering.N12.Lower.Classification

open scoped BigOperators

def rootedCount (B I : ℕ) : ℕ :=
  if _hB : B ≤ 2 then
    if B = 2 ∧ I = 0 then 1 else 0
  else
    let split := ∑ k : Fin (B-2), ∑ j : Fin (I+1),
      Nat.choose I j.val * rootedCount (k.val+2) j.val *
        rootedCount (B-(k.val+1)) (I-j.val)
    if _hI : I = 0 then split
    else split + I * (rootedCount (B+1) (I-1) -
      ∑ j : Fin I, Nat.choose (I-1) j.val * rootedCount 3 j.val *
        rootedCount B (I-1-j.val))
termination_by 2*I+B
decreasing_by all_goals omega

theorem rootedCount_six_values :
    [rootedCount 9 1, rootedCount 9 2, rootedCount 9 3,
      rootedCount 10 1, rootedCount 10 2, rootedCount 11 1] =
      [5005,90090,2252250,19448,388960,75582] := by
  native_decide

theorem rootedCount_six_total : rootedCount 9 1 + rootedCount 9 2 + rootedCount 9 3 +
    rootedCount 10 1 + rootedCount 10 2 + rootedCount 11 1 = 2831335 := by
  have h := rootedCount_six_values
  simp only [List.cons.injEq] at h
  omega

end DiskCovering.N12.Lower.Classification
