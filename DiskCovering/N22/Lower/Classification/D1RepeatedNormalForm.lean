module

public import DiskCovering.N22.Lower.Classification.D1GapCounts
public import DiskCovering.N22.Lower.Classification.RepeatedLargeFanExclusion

@[expose] public section

/-! The actual K=7 D1 annulus, now consuming the proved repeated-owner
large-fan theorem.  The repeated owner is the same original center on its
two consecutive support occurrences. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem thirteen_repeated_fanSteps_le_two
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7)
    (i : Fin C.cycle.length) : C.fanSteps i≤2 := by
  have hthree := C.thirteen_fanSteps_le_three hB hk i
  by_contra hn
  have hstep : C.fanSteps i=3 := by omega
  have hne : C.previousOwner i≠C.nextOwner i := by
    intro hsame
    have hz := (D.ownerSteps_zero_iff (Or.inl hB) _ _).mpr hsame
    change C.fanSteps i=0 at hz
    omega
  apply C.d1_repeated_four_owner_fan_impossible hB hk hK i (C.fanOwners i)
  · rw [C.fanOwners_card hB,hstep]
  · exact C.thirteen_actual_fan hB hk i
  · exact C.previousOwner_mem_fan i
  · exact C.nextOwner_mem_fan hB i
  · exact hne
  · exact C.fan_support_only_endpoints hB hk (by omega) i

theorem thirteen_repeated_one_zero_gap
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7) :
    C.oneStepFans.card=1 :=
  C.thirteen_repeated_one_zero_gap_of_step_bound hB hk hK
    (C.thirteen_repeated_fanSteps_le_two hB hk hK)

theorem thirteen_repeated_actual_normal_form
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7) :
    (∃! i:Fin C.cycle.length,C.previousOwner i=C.nextOwner i) ∧
      (∀ i,C.fanSteps i≤2) ∧ C.oneStepFans.card=1 ∧
      (∑ i,C.fanSteps i)=13 := by
  exact ⟨C.thirteen_repeated_owner_consecutive hB hk hK,
    C.thirteen_repeated_fanSteps_le_two hB hk hK,
    C.thirteen_repeated_one_zero_gap hB hk hK,
    by rw [C.thirteen_fanSteps_sum hB hk (by omega),hB]⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
