module

public import DiskCovering.N23.Lower.Classification.B15CapDoubleFans
public import DiskCovering.N23.Lower.Classification.B15ThreeCapNoLongNN
public import DiskCovering.N23.Lower.Classification.B15ThreeCapOwners

@[expose] public section

/-! Close the actual three-cap/full-seven-wheel/two-repeat branch,
including long caps, and combine it with the existing one- and two-cap
exclusions. All cap faces, original star paths and all fifteen boundary
owners are retained. The final result is a necessary condition on the
remaining R2 configurations, not an exclusion of the entire R2 family.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace LongCap
variable {D} {a : Fin D.B} (P : D.LongCap a)

include P in
/-- The original short-ear member of a long cap is a three-owner group
with at most one selected supporter once the two original middle owners
are proved absent from the original shallow-fan union. -/
theorem short_ear_selected_le_one_of_middles_missed
    (hq : D.outsideCentral.card=0)
    (hm : advance a 1∈D.missedFanOwners hq ∧ advance a 2∈D.missedFanOwners hq)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o) :
    ∃ b∈D.shortEarStarts,(T∩window b).card≤1 := by
  have hn (j : Fin D.B) (hj : j∈D.missedFanOwners hq) : j∉T := by
    intro ht
    obtain ⟨i,hi⟩:=hT j ht
    exact (Finset.mem_sdiff.mp hj).2 (hi ▸ D.support_mem_fanOwnerUnion hq i)
  have hn1 : advance a 1∉T:=hn _ hm.1
  have hn2 : advance a 2∉T:=hn _ hm.2
  have htwo : P.diagonal=0 ∨ P.diagonal=1 := by
    have h : ∀ t : Fin 2,t=0 ∨ t=1 := by decide
    exact h P.diagonal
  rcases htwo with ht | ht
  · have ha : a∈D.shortEarStarts := by
      apply (D.mem_shortEarStarts a).mpr
      refine ⟨P.ear,P.face_outer 0,?_⟩
      change D.outerIndices (P.face 0)=window a
      simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape,ht,ite_true] using P.face_indices 0
    refine ⟨a,ha,?_⟩
    have hsub : T∩window a⊆{a} := by
      intro o ho
      obtain ⟨hot,how⟩:=Finset.mem_inter.mp ho
      have hw : window a={a,advance a 1,advance a 2} := by
        simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hw] at how
      simp only [Finset.mem_insert,Finset.mem_singleton] at how
      rcases how with rfl | rfl | rfl
      · simp
      · exact (hn1 hot).elim
      · exact (hn2 hot).elim
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)
  · have ha : advance a 1∈D.shortEarStarts := by
      apply (D.mem_shortEarStarts _).mpr
      refine ⟨P.ear,P.face_outer 0,?_⟩
      change D.outerIndices (P.face 0)=window (advance a 1)
      simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape,ht,ite_true,ite_eq_right (by decide : (1 : Fin 2)≠0)]
        using P.face_indices 0
    refine ⟨advance a 1,ha,?_⟩
    have hsub : T∩window (advance a 1)⊆{advance a 3} := by
      intro o ho
      obtain ⟨hot,how⟩:=Finset.mem_inter.mp ho
      have hw : window (advance a 1)={advance a 1,advance a 2,advance a 3} := by
        simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hw] at how
      simp only [Finset.mem_insert,Finset.mem_singleton] at how
      rcases how with rfl | rfl | rfl
      · exact (hn1 hot).elim
      · exact (hn2 hot).elim
      · simp
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

end LongCap

theorem b15_three_cap_seven_wheel_two_repeat_impossible
    (hB : D.B=15) (hc : D.capCount=3) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) : False := by
  by_cases hl : D.longChordStarts.card=0
  · exact D.b15_three_cap_no_long_seven_wheel_two_repeat_impossible hB hc hl hd hr
  · obtain ⟨a,ha⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hl)
    obtain ⟨P⟩:=D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
    let S:=D.chosenOriginStar
    let hq:=(D.fifteen_owner_central_counts hB).2.2
    let G:=b15NormalGroupingOfFanPosition D S hB hd hq
      (D.b15_three_cap_fanPosition_injective hB hc hq)
    have hselected : ∀ o∈G.usedOwners,∃ i,D.supportOwner i=o := by
      intro o ho
      obtain ⟨c,_,hc⟩:=Finset.mem_image.mp ho
      exact ⟨chargeEdge D S G.shell_neighbors c,hc⟩
    obtain ⟨b,hb,hinter⟩:=P.short_ear_selected_le_one_of_middles_missed hq
      (P.three_cap_middles_missed hB hc hq) G.usedOwners hselected
    have hcard : (window b).card=3 := by
      rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB b 3 (by omega)]
    exact b15_seven_wheel_group_good_cap_false D S G hB hd hr (window b) hcard hinter
      (D.short_ear_block_short hB hb).le

theorem b15_three_cap_seven_wheel_repeated_le_one
    (hB : D.B=15) (hc : D.capCount=3) (hd : D.rootDegree=7) :
    D.centralAngularCycle.repeatedOwners.card≤1 := by
  have hu:=D.centralAngularCycle.actual_repeated_count_le_two
  by_contra hn
  have hr : D.centralAngularCycle.repeatedOwners.card=2 := by omega
  exact D.b15_three_cap_seven_wheel_two_repeat_impossible hB hc hd hr

/-- All positive cap counts are actual values one, two or three. The
single-cap theorem uses its own true collar; the two- and three-cap
theorems retain their original fan maps and cap components. -/
theorem b15_positive_caps_seven_wheel_repeated_le_one
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7) :
    D.centralAngularCycle.repeatedOwners.card≤1 := by
  rcases D.b15_positive_cap_cases hB hc with h1 | h2 | h3
  · exact D.b15_single_cap_seven_wheel_repeated_le_one hB h1 hd
  · have hu:=D.centralAngularCycle.actual_repeated_count_le_two
    by_contra hn
    have hr : D.centralAngularCycle.repeatedOwners.card=2 := by omega
    exact D.b15_two_cap_seven_wheel_two_repeat_impossible hB h2 hd hr
  · exact D.b15_three_cap_seven_wheel_repeated_le_one hB h3 hd

/-- The same original zero-to-support injection also bounds actual zero
fans. This does not infer degree seven from fan data. -/
theorem b15_positive_caps_seven_wheel_zero_fans_le_one
    (hB : D.B=15) (hc : 0<D.capCount) (hd : D.rootDegree=7) : D.zeroFans.card≤1 := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  let f : {i // i∈D.zeroFans} → {j // j∈D.centralAngularCycle.repeatedOwners} :=
    fun i=>⟨D.centralSupportSlot i.val,
      D.zero_support_repeated hq i.val (Finset.mem_filter.mp i.property).2⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact D.zero_support_injective hq (Finset.mem_filter.mp i.property).2
      (Finset.mem_filter.mp j.property).2 (congrArg Subtype.val he)
  have hcard:=Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hcard
  exact hcard.trans (D.b15_positive_caps_seven_wheel_repeated_le_one hB hc hd)

/-- A single original fan-start map works in every actual B15 cap case.
This is a derived incidence theorem, independent of any root-degree or
NN-price assumption. -/
theorem b15_fanPosition_injective (hB : D.B=15) (hq : D.outsideCentral.card=0) :
    Function.Injective (D.fanPosition hq) := by
  by_cases hl : D.longChordStarts.card=0
  · exact D.b15_no_long_fanPosition_injective hB hq hl
  · have hc : 0<D.capCount := by
      have h:=D.b15_cap_count_eq hB
      have hp:=Nat.pos_of_ne_zero hl
      omega
    rcases D.b15_positive_cap_cases hB hc with h1 | h2 | h3
    · exact (hl (D.b15_one_cap_consecutive hB h1).1).elim
    · exact D.b15_two_cap_fanPosition_injective hB h2 hq
    · exact D.b15_three_cap_fanPosition_injective hB h3 hq

/-- The correct codomain retains original labels but contains only
owners occurring in an actual shallow fan. Missing cap owners remain
part of the original cover and are not elements of this subtype. -/
def fanPositionToOwners (hq : D.outsideCentral.card=0)
    (p : Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i)) :
    {o : Fin D.B // o∈D.fanOwnerUnion hq} :=
  ⟨D.fanPosition hq p,by
    rw [←D.fanPosition_image hq]
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩

theorem b15_fanPositionToOwners_bijective (hB : D.B=15)
    (hq : D.outsideCentral.card=0) : Function.Bijective (D.fanPositionToOwners hq) := by
  constructor
  · intro p q he
    apply D.b15_fanPosition_injective hB hq
    exact congrArg Subtype.val he
  · intro o
    have ho : o.val∈Finset.univ.image (D.fanPosition hq) := by
      rw [D.fanPosition_image hq]
      exact o.property
    obtain ⟨p,_,hp⟩:=Finset.mem_image.mp ho
    exact ⟨p,Subtype.ext hp⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
