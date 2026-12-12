module

public import DiskCovering.N16.Lower.Classification.FiveCycleAdjacentSupport
public import DiskCovering.N16.Lower.Classification.FiveCycleSingleShared

@[expose] public section

/-! Assemble the three exact repeated-support exclusions into the complete
five-site support-injectivity statement. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- For five indices, if nonadjacent repetition and two disjoint adjacent
repetitions are excluded, one repeated adjacent pair leaves four distinct
support owners. -/
theorem fiveSingleSupports_injective_of_pattern (s : SmallCycleInput 5)
    (hn : ∀ i : Fin 5, s.support i ≠ s.support (next (next i)))
    (hd : ∀ i : Fin 5, ¬ (s.support i = s.support (next i) ∧
      s.support (next (next i)) = s.support (next (next (next i)))))
    (i : Fin 5) (hi : s.support i = s.support (next i)) :
    Function.Injective (fiveSingleSupports s i) := by
  intro a b hab
  have hn0 := hn 0
  have hn1 := hn 1
  have hn2 := hn 2
  have hn3 := hn 3
  have hn4 := hn 4
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hd3 := hd 3
  have hd4 := hd 4
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp_all [fiveSingleSupports, next]

/-- The five actual support owners are all distinct whenever the real
five-cycle has nonzero winding and at most eleven boundary owners. -/
theorem fiveCycle_support_injective (s : SmallCycleInput 5) (hB : s.B ≤ 11)
    (hwind : (∑ i : Fin 5, signedIncrement (s.point i) (s.point (next i))) ≠ 0) :
    Function.Injective s.support := by
  have hn : ∀ i : Fin 5, s.support i ≠ s.support (next (next i)) :=
    fiveCycle_nonadjacent_support_ne s hwind
  have hd : ∀ i : Fin 5, ¬ (s.support i = s.support (next i) ∧
      s.support (next (next i)) = s.support (next (next (next i)))) :=
    fiveCycle_not_two_adjacent_shared s hwind
  have ha : ∀ i : Fin 5, s.support i ≠ s.support (next i) := by
    intro i hi
    apply hwind
    have hdist := fiveSingleSupports_injective_of_pattern s hn hd i hi
    exact angle_zero_of_abs_lt_two_pi (fiveCycle_coe_sum_zero s)
      (fiveCycle_of_single_adjacent_shared s hB i hi hdist)
  intro a b hab
  have hn0 := hn 0
  have hn1 := hn 1
  have hn2 := hn 2
  have hn3 := hn 3
  have hn4 := hn 4
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have ha3 := ha 3
  have ha4 := ha 4
  fin_cases a <;> fin_cases b <;> simp_all [next]

end
end DiskCovering.N16.Lower.Classification
