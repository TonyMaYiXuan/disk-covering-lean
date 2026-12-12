module

public import DiskCovering.N22.Lower.Classification.D1FanSupport

@[expose] public section

/-! Exact finite gap counts for the original actual D1 fans.  One step
means a zero omitted-owner gap; two steps means one omitted original
owner.  The repeated branch's final count theorem explicitly consumes the
separate repeated-owner large-fan exclusion through its step bound. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def oneStepFans : Finset (Fin C.cycle.length) :=
  Finset.univ.filter (fun i => C.fanSteps i=1)

theorem distinct_one_or_two_steps
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8)
    (i : Fin C.cycle.length) : C.fanSteps i=1 ∨ C.fanSteps i=2 := by
  have hp := C.thirteen_distinct_fanSteps_pos hB hk hK i
  have hu := C.thirteen_distinct_fanSteps_le_two hB hk hK i
  omega

theorem thirteen_distinct_three_zero_gaps
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8) :
    C.oneStepFans.card=3 := by
  have hp (i : Fin C.cycle.length) :
      C.fanSteps i+(if C.fanSteps i=1 then 1 else 0)=2 := by
    rcases C.distinct_one_or_two_steps hB hk hK i with h | h <;> simp [h]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hp i)
  rw [Finset.sum_add_distrib,C.thirteen_fanSteps_sum hB hk (by omega)] at hs
  have hones : (∑ i:Fin C.cycle.length,if C.fanSteps i=1 then 1 else 0)=
      C.oneStepFans.card := by simp [oneStepFans]
  rw [hones] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hB,hk] at hs
  omega

theorem thirteen_repeated_zero_steps_card
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7) :
    C.zeroFanVertices.card=1 := by
  rw [C.zeroFanVertices_card hB hk (by omega),hk,hK]

/-- This is only the arithmetic consumer of the separate K=7 large-fan
bound.  The premise is not used as a substitute for that geometric bound.
-/
theorem thirteen_repeated_one_zero_gap_of_step_bound
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=7)
    (hupper : ∀ i,C.fanSteps i≤2) : C.oneStepFans.card=1 := by
  have hp (i : Fin C.cycle.length) :
      C.fanSteps i+(if C.fanSteps i=1 then 1 else 0)+
        2*(if C.fanSteps i=0 then 1 else 0)=2 := by
    have h := hupper i
    interval_cases hstep : C.fanSteps i <;> norm_num [hstep]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hp i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  rw [C.thirteen_fanSteps_sum hB hk (by omega)] at hs
  have hones : (∑ i:Fin C.cycle.length,if C.fanSteps i=1 then 1 else 0)=
      C.oneStepFans.card := by simp [oneStepFans]
  have hzero : (∑ i:Fin C.cycle.length,if C.fanSteps i=0 then 1 else 0)=
      C.zeroFanVertices.card := by
    have heq : Finset.univ.filter (fun i => C.fanSteps i=0)=C.zeroFanVertices := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,C.mem_zeroFanVertices]
    rw [← Finset.sum_filter,heq]
    simp
  rw [hones,hzero,C.thirteen_repeated_zero_steps_card hB hk hK] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hB,hk] at hs
  omega

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
