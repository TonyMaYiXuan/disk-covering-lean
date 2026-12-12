module

public import DiskCovering.N23.Lower.Classification.B15TwoCapFourThree

@[expose] public section

/-! Three genuine short outer caps, a full seven-wheel, and two repeated
physical supporters are incompatible. The proof reuses the original fan
map and the fixed N/NN prices. No cap face or circle owner is removed.

The no-long-cap fan-map argument is valid for any cap count. The generic
seven-wheel grouping lemmas below expose the proved original fan-map
injectivity as an ordinary local hypothesis, so another actual cap
classification can supply it without changing the geometry or prices.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

/-- Every owner absent from all shallow fans is a tip of an actual
short ear. The face census then pays for every such absent owner. -/
theorem b15_no_long_fanPosition_injective (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (hl : D.longChordStarts.card=0) :
    Function.Injective (D.fanPosition hq) := by
  apply D.fanPosition_injective_of_union_card hq
  have hm:=D.missed_owner_count_no_long hB hq hl
  rw [missedFanOwners,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin] at hm
  have hu : (D.fanOwnerUnion hq).card≤D.B := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (D.fanOwnerUnion hq))
  have hc:=D.b15_cap_count_eq hB
  rw [hl,Nat.add_zero] at hc
  have hs:=D.fanLength_sum_add_caps hq
  omega

namespace OriginEarStar
variable (S : OriginStar D)

theorem normalPair_of_collision_of_fanPosition
    (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (D.fanPosition hq))
    (f g : NormalFace D S) (hne : f≠g)
    (he : chargeOwner D S hz (.inl f)=chargeOwner D S hz (.inl g)) :
    ∃ P : NormalPair D S,(P.left=f ∧ P.right=g) ∨ (P.left=g ∧ P.right=f) := by
  have hidx : normalIndex D S f.val f.property≠normalIndex D S g.val g.property := by
    intro hi
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact (normalIndex_face D S f.val f.property).symm.trans
      ((congrArg D.centralBoundary.insideFace hi).trans (normalIndex_face D S g.val g.property))
  rcases D.support_collision_zero_of_injective hq hinj hidx he with h | h
  · exact ⟨⟨f,g,h.2,he⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨g,f,h.2,he.symm⟩,Or.inr ⟨rfl,rfl⟩⟩

theorem b15NormalGroupingOfFanPosition (hB : D.B=15) (hd : D.rootDegree=7)
    (hq : D.outsideCentral.card=0) (hinj : Function.Injective (D.fanPosition hq)) :
    NormalOwnerGrouping.Data D S := {
  shell_neighbors:=single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
  no_patch:=(b15_seven_wheel_normal_count D S hB hd).2
  collision:=normalPair_of_collision_of_fanPosition D S _ hq hinj }

theorem b15_seven_wheel_group_two_counts (G : NormalOwnerGrouping.Data D S)
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) :
    Fintype.card G.SingleOwner=3 ∧ Fintype.card G.PairOwner=2 ∧ G.usedOwners.card=5 := by
  have hn : G.normalCount=7:=(b15_seven_wheel_normal_count D S hB hd).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := by
    have hcard:=b15_seven_wheel_normal_count D S hB hd
    rw [charge_card D S,hcard.1,hcard.2,D.centralBoundary_size,
      (D.fifteen_owner_central_counts hB).1]
  have hrepeat : G.repeatCount=2 := by
    change (selectedRepeatedOwners D S G.shell_neighbors).card=2
    rw [NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors hfull,hr]
  have hp:=G.pair_type_count
  have hs:=G.single_pair_count
  have hu:=G.used_count
  omega

theorem b15_seven_wheel_group_two_repeat_zero_count (G : NormalOwnerGrouping.Data D S)
    (hB : D.B=15) (hd : D.rootDegree=7) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) : D.zeroFans.card=2 := by
  let f : G.PairOwner → {i // i∈D.zeroFans}:=
    fun o=>⟨(G.pair o).nextIndex,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(G.pair o).zero_middle hq⟩⟩
  have hinj : Function.Injective f := by
    intro o p he
    apply Subtype.ext
    have hi : (G.pair o).nextIndex=(G.pair p).nextIndex:=congrArg Subtype.val he
    have hs:=congrArg D.supportOwner hi
    rw [(G.pair o).support_next,(G.pair p).support_next,G.pair_owner,G.pair_owner] at hs
    exact hs
  have hlo:=Fintype.card_le_of_injective f hinj
  have hp : Fintype.card G.PairOwner=2:=
    (b15_seven_wheel_group_two_counts D S G hB hd hr).2.1
  simp only [Fintype.card_coe,hp] at hlo
  exact le_antisymm (D.zero_fan_count_le_two hq) hlo

/-- An actual three-owner group with its original arc sum and selected
intersection is sufficient. This lemma makes no assumption on cap count. -/
theorem b15_seven_wheel_group_good_cap_false (G : NormalOwnerGrouping.Data D S)
    (hB : D.B=15) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2)
    (K : Finset (Fin D.B)) (hK : K.card=3)
    (hinter : (G.usedOwners∩K).card≤1) (harc : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤1/6) : False := by
  have hcounts:=b15_seven_wheel_group_two_counts D S G hB hd hr
  have hs : Fintype.card G.SingleOwner=3:=hcounts.1
  have hp : Fintype.card G.PairOwner=2:=hcounts.2.1
  have hu : G.usedOwners.card=5:=hcounts.2.2
  rcases G.cap_budget_cases K hK hinter harc with h | h | h
  all_goals
    dsimp only [NormalOwnerGrouping.Data.emptyCapBudget,NormalOwnerGrouping.Data.singleCapBudget,
      NormalOwnerGrouping.Data.pairCapBudget,NormalOwnerGrouping.Data.baseCost] at h
    simp only [hB,hs,hp,hu] at h
    norm_num [DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CE,DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CH,
      DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.eta,gapCap] at h

end OriginEarStar

theorem short_ear_base_fan_one_of_two_selected_no_long (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (hl : D.longChordStarts.card=0)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) (hcard : 1<(T∩window a).card) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),D.fanLength i=1 ∧
      ({a,advance a 2} : Finset (Fin D.B))=
        {D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ} := by
  obtain ⟨i,k,hpair⟩:=D.short_ear_base_fan_of_no_long hB hq hl ha
  have hsel:=D.short_ear_two_selected_endpoints hq T hT ha hcard
  have hboth : ∀ o∈({D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ} :
      Finset (Fin D.B)),o∈T := by
    intro o ho
    rw [←hpair] at ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl
    · exact hsel.1
    · exact hsel.2
  refine ⟨i,k,?_,hpair⟩
  by_contra hlen
  have hlarge : 2≤D.fanLength i := by have hk:=k.isLt;omega
  have hinj:=D.b15_no_long_fanPosition_injective hB hq hl
  by_cases hk : k.val=0
  · obtain ⟨j,hj⟩:=hT (D.fanOwner hq i k.succ)
      (hboth (D.fanOwner hq i k.succ) (by simp))
    exact D.interior_fan_owner_not_support_of_injective hq hinj i k.succ
      (by simp) (by simp only [Fin.val_succ];omega) j hj.symm
  · obtain ⟨j,hj⟩:=hT (D.fanOwner hq i k.castSucc)
      (hboth (D.fanOwner hq i k.castSucc) (by simp))
    exact D.interior_fan_owner_not_support_of_injective hq hinj i k.castSucc
      (Nat.pos_of_ne_zero hk) k.isLt j hj.symm

theorem b15_no_long_short_ear_selected_le_one (hB : D.B=15)
    (hq : D.outsideCentral.card=0) (hl : D.longChordStarts.card=0)
    (hshort : 2≤D.shortEarStarts.card)
    (hone : ∀ i j : Fin D.centralBoundary.size,D.fanLength i=1 → D.fanLength j=1 → i=j)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ i,D.supportOwner i=o) :
    ∃ a∈D.shortEarStarts,(T∩window a).card≤1 := by
  obtain ⟨A,hA,hcard⟩:=Finset.exists_subset_card_eq hshort
  let e : Fin 2↪o Fin D.B:=A.orderEmbOfFin hcard
  have he (i : Fin 2) : e i∈D.shortEarStarts:=hA (A.orderEmbOfFin_mem hcard i)
  have hne : e 0≠e 1:=e.injective.ne (by decide)
  by_cases h0 : (T∩window (e 0)).card≤1
  · exact ⟨e 0,he 0,h0⟩
  by_cases h1 : (T∩window (e 1)).card≤1
  · exact ⟨e 1,he 1,h1⟩
  obtain ⟨i,k,hi,hki⟩:=D.short_ear_base_fan_one_of_two_selected_no_long hB hq hl
    T hT (he 0) (by omega)
  obtain ⟨j,l,hj,hlj⟩:=D.short_ear_base_fan_one_of_two_selected_no_long hB hq hl
    T hT (he 1) (by omega)
  have hij:=hone i j hi hj
  subst j
  have hkl : k=l := by
    apply Fin.ext
    have hk:=k.isLt
    have hl:=l.isLt
    simp only [hi] at hk hl
    omega
  subst l
  have hp : ({e 0,advance (e 0) 2} : Finset (Fin D.B))=
      {e 1,advance (e 1) 2}:=hki.trans hlj.symm
  have hsub : ({e 0,advance (e 0) 2} : Finset (Fin D.B))⊆window (e 0)∩window (e 1) := by
    intro o ho
    apply Finset.mem_inter.mpr
    constructor
    · simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl | rfl <;> simp [window,advance,Function.iterate_succ_apply']
    · rw [hp] at ho
      simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl | rfl <;> simp [window,advance,Function.iterate_succ_apply']
  have hpair : ({e 0,advance (e 0) 2} : Finset (Fin D.B)).card=2 := by
    have hn:=(DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
      ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB (e 0)).1
    simp [hn]
  have hlo:=Finset.card_le_card hsub
  have hhi:=D.short_ear_inter_le_one hB (he 0) (he 1) hne
  omega

/-- The full three-cap family has fan length at most three. No long-cap
assumption is needed for this scalar consequence of two actual zero fans. -/
theorem b15_three_cap_two_zero_one_fan_count (hB : D.B=15) (hc : D.capCount=3)
    (hz : D.zeroFans.card=2) :
    ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card≤1 := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hsize : D.centralBoundary.size=7:=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  have hsum : (∑ i : Fin D.centralBoundary.size,D.fanLength i)=12 := by
    have h:=D.fanLength_sum_add_caps hq
    rw [hB,hc] at h
    omega
  have hpoint (i : Fin D.centralBoundary.size) :
      D.fanLength i+(if D.fanLength i=0 then 3 else 0)+
        (if D.fanLength i=1 then 2 else 0)≤3 := by
    have hb:=D.b15_three_caps_fan_le_three hB hc hq i
    split_ifs <;> omega
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hpoint i)
  have hleft : (∑ i : Fin D.centralBoundary.size,
      (D.fanLength i+(if D.fanLength i=0 then 3 else 0)+(if D.fanLength i=1 then 2 else 0)))=
      12+3*D.zeroFans.card+2*((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=1)).card := by
    simp [Finset.sum_add_distrib,Finset.sum_ite,hsum,zeroFans,Nat.mul_comm]
  have hright : (∑ _i : Fin D.centralBoundary.size,(3 : ℕ))=21 := by simp [hsize]
  rw [hleft,hright,hz] at hs
  omega

/-- Actual no-long three-cap branch. In particular all three cap faces
and all fifteen circle owners remain in the original geometric object. -/
theorem b15_three_cap_no_long_seven_wheel_two_repeat_impossible
    (hB : D.B=15) (hc : D.capCount=3) (hl : D.longChordStarts.card=0)
    (hd : D.rootDegree=7) (hr : D.centralAngularCycle.repeatedOwners.card=2) : False := by
  let S:=D.chosenOriginStar
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  let G:=b15NormalGroupingOfFanPosition D S hB hd hq (D.b15_no_long_fanPosition_injective hB hq hl)
  have hz:=b15_seven_wheel_group_two_repeat_zero_count D S G hB hd hq hr
  have honecount:=D.b15_three_cap_two_zero_one_fan_count hB hc hz
  have hone (i j : Fin D.centralBoundary.size) (hi : D.fanLength i=1)
      (hj : D.fanLength j=1) : i=j :=
    Finset.card_le_one.mp honecount i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have hshort : 2≤D.shortEarStarts.card := by
    have h:=D.b15_cap_count_eq hB
    rw [hc,hl,Nat.add_zero] at h
    omega
  have hselected : ∀ o∈G.usedOwners,∃ i,D.supportOwner i=o := by
    intro o ho
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp ho
    exact ⟨chargeEdge D S G.shell_neighbors c,hc⟩
  obtain ⟨a,ha,hinter⟩:=D.b15_no_long_short_ear_selected_le_one hB hq hl hshort hone
    G.usedOwners hselected
  have hcard : (window a).card=3 := by
    rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  exact b15_seven_wheel_group_good_cap_false D S G hB hd hr (window a) hcard hinter
    (D.short_ear_block_short hB ha).le

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
