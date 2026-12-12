module

public import DiskCovering.N23.Lower.Classification.B15LongCapNN
public import DiskCovering.N23.Lower.Classification.B15TwoShortCapBudget

@[expose] public section

/-! Necessary geometric conditions after the continuous positive-cap
reductions.  These conclusions retain the actual residual configurations;
they do not provide an instance of the general outer-cap exclusion goal.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b15_three_cap_seven_wheel_no_repeat
    (hB : D.B=15) (hc : D.capCount=3) (hd : D.rootDegree=7) :
    D.centralAngularCycle.repeatedOwners.card=0 :=
  D.b15_three_cap_no_long_seven_wheel_no_repeat hB hc
    (D.b15_seven_wheel_no_long hB hd) hd

theorem b15_three_cap_seven_wheel_no_zero_fans
    (hB : D.B=15) (hc : D.capCount=3) (hd : D.rootDegree=7) : D.zeroFans.card=0 := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hempty : D.centralAngularCycle.repeatedOwners=∅:=
    Finset.card_eq_zero.mp (D.b15_three_cap_seven_wheel_no_repeat hB hc hd)
  have hz : D.zeroFans=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm:=D.zero_support_repeated hq i (Finset.mem_filter.mp hi).2
    rw [hempty] at hm
    exact Finset.notMem_empty _ hm
  rw [hz,Finset.card_empty]

/-- This statement holds for any cap count.  In the two-cap case the
two remaining short caps must therefore meet in an original endpoint.
No overlapping credits are added in its proof. -/
theorem b15_seven_wheel_one_repeat_short_caps_not_disjoint
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts) :
    ¬Disjoint (window a) (window b) := by
  intro hdis
  exact D.b15_two_disjoint_short_seven_wheel_one_repeat_impossible hB hd hr ha hb hdis

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
