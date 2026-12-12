module

public import DiskCovering.N23.Lower.Classification.B15RadialOuterCluster
public import DiskCovering.N23.Lower.Classification.PositiveFanSeparation
public import DiskCovering.N23.Lower.Classification.B15TwoCapSmallFans

@[expose] public section

/-! Actual positioning in the remaining two-cap seven-wheel branch.
The two distinct short caps have different unit base fans. Their one
common original owner makes these positive fans adjacent. The common
owner is precisely their shared original rim support. A six-step pair
of adjacent fans must hit both caps, by the real two-cluster theorem.
It cannot contain either unit fan; hence it would have to reach the two
outer support owners across a gap of three original shallow positions.
Two adjacent fans cannot do that. No fan words are enumerated.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem positive_intersection_from_injection
    (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (D.fanPosition hq))
    (hpos : ∀ i,0<D.fanLength i)
    {i j : Fin D.centralBoundary.size} {o : Fin D.B}
    (hi : o∈D.fanOwners hq i) (hj : o∈D.fanOwners hq j) :
    i=j ∨ finRotate D.centralBoundary.size i=j ∨
      finRotate D.centralBoundary.size j=i := by
  obtain ⟨p,hp,hpi⟩:=D.positive_fan_owner_position hq hpos i o hi
  obtain ⟨q,hq',hqj⟩:=D.positive_fan_owner_position hq hpos j o hj
  have he:=congrArg Sigma.fst (hinj (hp.trans hq'.symm))
  rcases hpi with hpi|hpi <;> rcases hqj with hqj|hqj
  · exact Or.inl (hpi.symm.trans (he.trans hqj))
  · exact Or.inr (Or.inr (hqj.symm.trans (he.symm.trans hpi)))
  · exact Or.inr (Or.inl (hpi.symm.trans (he.trans hqj)))
  · exact Or.inl ((finRotate D.centralBoundary.size).injective
      (hpi.symm.trans (he.trans hqj)))

/-- A real rim support can occur in precisely its two incident
positive fans. The original position injection is retained explicitly.
-/
theorem positive_support_mem_fan_indices
    (hq : D.outsideCentral.card=0)
    (hinj : Function.Injective (D.fanPosition hq))
    (hpos : ∀ i,0<D.fanLength i)
    (e t : Fin D.centralBoundary.size)
    (ho : D.supportOwner e∈D.fanOwners hq t) :
    t=e ∨ t=finRotate D.centralBoundary.size e := by
  obtain ⟨p,hp,hpt⟩:=D.positive_fan_owner_position hq hpos t (D.supportOwner e) ho
  let j:=finRotate D.centralBoundary.size e
  let z : Fin (D.fanLength j):=⟨0,hpos j⟩
  have hz : z.castSucc=0:=Fin.ext rfl
  have hq' : D.fanPosition hq ⟨j,z⟩=D.supportOwner e := by
    change D.fanOwner hq j z.castSucc=D.supportOwner e
    rw [hz,D.fanOwner_first]
    simp only [j,previous,Equiv.symm_apply_apply]
  have he:=congrArg Sigma.fst (hinj (hp.trans hq'.symm))
  change p.1=j at he
  rcases hpt with hpt|hpt
  · exact Or.inr (hpt.symm.trans he)
  · exact Or.inl ((finRotate D.centralBoundary.size).injective (hpt.symm.trans he))

theorem unit_fan_endpoint_supports (hq : D.outsideCentral.card=0)
    (a : Fin D.B) (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hi : D.fanLength i=1)
    (hpair : ({a,advance a 2} : Finset (Fin D.B))=
      {D.fanOwner hq i k.castSucc,D.fanOwner hq i k.succ}) :
    ({a,advance a 2} : Finset (Fin D.B))=
      {D.supportOwner (previous D.centralBoundary i),D.supportOwner i} := by
  have hk : k.val=0 := by have hk:=k.isLt;omega
  have hk₀ : k.castSucc=0:=Fin.ext hk
  have hk₁ : k.succ=Fin.last (D.fanLength i) := by
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_last,hk,hi]
  simpa only [hk₀,hk₁,D.fanOwner_first,D.fanOwner_last] using hpair

theorem unit_cap_endpoint_mem (hq : D.outsideCentral.card=0)
    {a : Fin D.B} {i : Fin D.centralBoundary.size}
    (hends : ({a,advance a 2} : Finset (Fin D.B))=
      {D.supportOwner (previous D.centralBoundary i),D.supportOwner i})
    {o : Fin D.B} (ho : o∈({a,advance a 2} : Finset (Fin D.B))) :
    o∈D.fanOwners hq i := by
  rw [hends] at ho
  rcases Finset.mem_insert.mp ho with h|h
  · subst o
    have hh:=D.support_mem_right_fan hq (previous D.centralBoundary i)
    simpa only [next_previous] using hh
  · rw [Finset.mem_singleton] at h
    subst o
    exact D.support_mem_left_fan hq i

theorem window_member_of_not_tip {a o : Fin D.B}
    (ho : o∈window a) (ht : o≠advance a 1) :
    o∈({a,advance a 2} : Finset (Fin D.B)) := by
  have hwindow : window a={a,advance a 1,advance a 2} := by
    simp only [window,advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
  rw [hwindow] at ho
  simp only [Finset.mem_insert,Finset.mem_singleton] at ho ⊢
  rcases ho with h|h|h
  · exact Or.inl h
  · exact (ht h).elim
  · exact Or.inr h

theorem cap_common_owner_in_unit_fans (hq : D.outsideCentral.card=0)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts) (hab : a≠b)
    {i j : Fin D.centralBoundary.size}
    (hei : ({a,advance a 2} : Finset (Fin D.B))=
      {D.supportOwner (previous D.centralBoundary i),D.supportOwner i})
    (hej : ({b,advance b 2} : Finset (Fin D.B))=
      {D.supportOwner (previous D.centralBoundary j),D.supportOwner j})
    {o : Fin D.B} (hoa : o∈window a) (hob : o∈window b) :
    o∈D.fanOwners hq i ∧ o∈D.fanOwners hq j := by
  have htips : advance a 1≠advance b 1 := by
    simpa only [advance,Function.iterate_succ_apply',Function.iterate_zero_apply] using
      (finRotate D.B).injective.ne hab
  have hnota : o≠advance a 1 := by
    intro he
    have hnotb : o≠advance b 1 := by
      intro hh
      exact htips (he.symm.trans hh)
    have hof:=D.unit_cap_endpoint_mem hq hej (D.window_member_of_not_tip hob hnotb)
    have htip:=D.short_ear_tip_not_in_fan hq j ha
    exact htip (he ▸ hof : advance a 1 ∈ D.fanOwners hq j)
  have hoi:=D.unit_cap_endpoint_mem hq hei (D.window_member_of_not_tip hoa hnota)
  have hnotb : o≠advance b 1 := by
    intro he
    exact D.short_ear_tip_not_in_fan hq i hb (he ▸ hoi : advance b 1 ∈ D.fanOwners hq i)
  exact ⟨hoi,D.unit_cap_endpoint_mem hq hej (D.window_member_of_not_tip hob hnotb)⟩

theorem distinct_caps_unit_fans_distinct (hB : D.B=15)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts) (hab : a≠b)
    {i j : Fin D.centralBoundary.size}
    (hei : ({a,advance a 2} : Finset (Fin D.B))=
      {D.supportOwner (previous D.centralBoundary i),D.supportOwner i})
    (hej : ({b,advance b 2} : Finset (Fin D.B))=
      {D.supportOwner (previous D.centralBoundary j),D.supportOwner j}) : i≠j := by
  intro he
  subst j
  have hp : ({a,advance a 2} : Finset (Fin D.B))={b,advance b 2}:=hei.trans hej.symm
  have hsub : ({a,advance a 2} : Finset (Fin D.B))⊆window a∩window b := by
    intro o ho
    apply Finset.mem_inter.mpr
    constructor
    · simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl|rfl <;> simp [window,advance,Function.iterate_succ_apply']
    · rw [hp] at ho
      simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl|rfl <;> simp [window,advance,Function.iterate_succ_apply']
  have hcard := Finset.card_le_card hsub
  have hne : a≠advance a 2 := (DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a).1
  rw [Finset.card_pair hne] at hcard
  have hle:=D.short_ear_inter_le_one hB ha hb hab
  omega

theorem unit_caps_common_support (hB : D.B=15)
    {a b : Fin D.B} (ha : a∈D.shortEarStarts) (hb : b∈D.shortEarStarts) (hab : a≠b)
    (i : Fin D.centralBoundary.size)
    (hei : ({a,advance a 2} : Finset (Fin D.B))=
      {D.supportOwner (previous D.centralBoundary i),D.supportOwner i})
    (hej : ({b,advance b 2} : Finset (Fin D.B))=
      {D.supportOwner i,D.supportOwner (finRotate D.centralBoundary.size i)}) :
    window a∩window b={D.supportOwner i} := by
  have haend : D.supportOwner i∈({a,advance a 2} : Finset (Fin D.B)) := by
    rw [hei];simp
  have hbend : D.supportOwner i∈({b,advance b 2} : Finset (Fin D.B)) := by
    rw [hej];simp
  have hin (c : Fin D.B) (h : D.supportOwner i∈({c,advance c 2} : Finset (Fin D.B))) :
      D.supportOwner i∈window c := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h <;> rw [h] <;>
      simp [window,advance,Function.iterate_succ_apply']
  have hm : D.supportOwner i∈window a∩window b :=
    Finset.mem_inter.mpr ⟨hin a haend,hin b hbend⟩
  have hc:=D.short_ear_inter_le_one hB ha hb hab
  ext o
  constructor
  · intro ho
    exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hc o ho _ hm)
  · intro ho
    rw [Finset.mem_singleton] at ho
    exact ho.symm ▸ hm

/-- The two real cap bases are consecutive unit fans. Their sole
common original owner is exactly the support on the edge between them.
All positions and endpoints are supplied from the original wheel.
-/
theorem b15_two_cap_seven_wheel_adjacent_unit_bases
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7) :
    ∃ a b : Fin D.B,a∈D.shortEarStarts ∧ b∈D.shortEarStarts ∧ a≠b ∧
      ∃ i : Fin D.centralBoundary.size,
        D.fanLength i=1 ∧ D.fanLength (finRotate D.centralBoundary.size i)=1 ∧
        ({a,advance a 2} : Finset (Fin D.B))=
          {D.supportOwner (previous D.centralBoundary i),D.supportOwner i} ∧
        ({b,advance b 2} : Finset (Fin D.B))=
          {D.supportOwner i,D.supportOwner (finRotate D.centralBoundary.size i)} ∧
        window a∩window b={D.supportOwner i} := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hl:=D.b15_seven_wheel_no_long hB hd
  have hcount : D.shortEarStarts.card=2 := by
    have h:=D.b15_cap_count_eq hB
    rw [hc,hl,Nat.add_zero] at h
    exact h.symm
  let e : Fin 2↪o Fin D.B:=D.shortEarStarts.orderEmbOfFin hcount
  have he (j : Fin 2) : e j∈D.shortEarStarts:=D.shortEarStarts.orderEmbOfFin_mem hcount j
  have hne : e 0≠e 1:=e.injective.ne (by decide)
  obtain ⟨i,k,hi,hki⟩:=D.b15_positive_caps_seven_wheel_short_cap_unit_fan
    hB (by omega) hd (he 0)
  obtain ⟨j,l,hj,hlj⟩:=D.b15_positive_caps_seven_wheel_short_cap_unit_fan
    hB (by omega) hd (he 1)
  have hei:=D.unit_fan_endpoint_supports hq (e 0) i k hi hki
  have hej:=D.unit_fan_endpoint_supports hq (e 1) j l hj hlj
  have hij:=D.distinct_caps_unit_fans_distinct hB (he 0) (he 1) hne hei hej
  have hmeet:=D.b15_positive_caps_seven_wheel_short_caps_not_disjoint
    hB (by omega) hd (he 0) (he 1)
  obtain ⟨o,hoa,hob⟩ : ∃ o,o∈window (e 0) ∧ o∈window (e 1) := by
    by_contra hn
    exact hmeet (Finset.disjoint_left.mpr (fun o ha hb=>hn ⟨o,ha,hb⟩))
  have ho:=D.cap_common_owner_in_unit_fans hq (he 0) (he 1) hne hei hej hoa hob
  have hpos (t : Fin D.centralBoundary.size) : 0<D.fanLength t :=
    D.b15_positive_caps_seven_wheel_fans_positive hB (by omega) hd t
  rcases D.positive_intersection_from_injection hq
    (D.b15_two_cap_fanPosition_injective hB hc hq) hpos ho.1 ho.2 with h|h|h
  · exact (hij h).elim
  · have hej' : ({e 1,advance (e 1) 2} : Finset (Fin D.B))=
        {D.supportOwner i,D.supportOwner (finRotate D.centralBoundary.size i)} := by
      rw [←h] at hej
      simpa only [previous,Equiv.symm_apply_apply] using hej
    exact ⟨e 0,e 1,he 0,he 1,hne,i,hi,by simpa only [h] using hj,hei,hej',
      D.unit_caps_common_support hB (he 0) (he 1) hne i hei hej'⟩
  · have hei' : ({e 0,advance (e 0) 2} : Finset (Fin D.B))=
        {D.supportOwner j,D.supportOwner (finRotate D.centralBoundary.size j)} := by
      rw [←h] at hei
      simpa only [previous,Equiv.symm_apply_apply] using hei
    exact ⟨e 1,e 0,he 1,he 0,hne.symm,j,hj,by simpa only [h] using hi,hej,hei',
      D.unit_caps_common_support hB (he 1) (he 0) hne.symm j hej hei'⟩

theorem seven_small_rotation_ne (hsize : D.centralBoundary.size=7)
    (i : Fin D.centralBoundary.size) (n : ℕ) (hn : 0<n) (hsmall : n<7) :
    (finRotate D.centralBoundary.size)^[n] i≠i := by
  intro he
  have hv:=congrArg Fin.val he
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val] at hv
  have hi:=i.isLt
  simp only [hsize] at hv hi
  omega

theorem two_unit_outer_fans_separated (hsize : D.centralBoundary.size=7)
    (i : Fin D.centralBoundary.size) :
    previous D.centralBoundary i≠finRotate D.centralBoundary.size
        (finRotate D.centralBoundary.size i) ∧
      finRotate D.centralBoundary.size (previous D.centralBoundary i)≠
        finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i) ∧
      finRotate D.centralBoundary.size (finRotate D.centralBoundary.size
        (finRotate D.centralBoundary.size i))≠previous D.centralBoundary i := by
  have h₂:=D.seven_small_rotation_ne hsize i 2 (by omega) (by omega)
  have h₃:=D.seven_small_rotation_ne hsize i 3 (by omega) (by omega)
  have h₄:=D.seven_small_rotation_ne hsize i 4 (by omega) (by omega)
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at h₂ h₃ h₄
  refine ⟨?_,?_,?_⟩
  · intro he
    have hh:=congrArg (finRotate D.centralBoundary.size) he
    rw [next_previous] at hh
    exact h₃ hh.symm
  · intro he
    rw [next_previous] at he
    exact h₂ he.symm
  · intro he
    have hh:=congrArg (finRotate D.centralBoundary.size) he
    rw [next_previous] at hh
    exact h₄ hh

/-- Every input is produced by the actual seven-wheel reductions.
The two short caps, their adjacent unit bases, the common support,
and positivity are not extra positional hypotheses.
-/
theorem b15_two_cap_seven_wheel_no_adjacent_three
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7)
    (t : Fin D.centralBoundary.size) (ht : D.fanLength t=3)
    (htn : D.fanLength (finRotate D.centralBoundary.size t)=3) : False := by
  let hq:=(D.fifteen_owner_central_counts hB).2.2
  have hsize : D.centralBoundary.size=7:=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  obtain ⟨a,b,ha,hb,hab,i,hi,hni,hei,hej,_⟩:=
    D.b15_two_cap_seven_wheel_adjacent_unit_bases hB hc hd
  let K:=D.adjacentFanOwners hq t
  have hinj:=D.b15_two_cap_fanPosition_injective hB hc hq
  have hpos (s : Fin D.centralBoundary.size) : 0<D.fanLength s :=
    D.b15_positive_caps_seven_wheel_fans_positive hB (by omega) hd s
  have support_in_pair (e : Fin D.centralBoundary.size) (ho : D.supportOwner e∈K) :
      t=e ∨ t=finRotate D.centralBoundary.size e ∨
        finRotate D.centralBoundary.size t=e ∨
        finRotate D.centralBoundary.size t=finRotate D.centralBoundary.size e := by
    rcases Finset.mem_union.mp ho with ho|ho
    · rcases D.positive_support_mem_fan_indices hq hinj hpos e t ho with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases D.positive_support_mem_fan_indices hq hinj hpos e _ ho with h|h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hshared : D.supportOwner i∉K := by
    intro ho
    rcases support_in_pair i ho with h|h|h|h
    · rw [h,hi] at ht;omega
    · rw [h,hni] at ht;omega
    · rw [h,hi] at htn;omega
    · rw [h,hni] at htn;omega
  have some_endpoint (c : Fin D.B) (hcap : c∈D.shortEarStarts) :
      ∃ o,o∈({c,advance c 2} : Finset (Fin D.B)) ∧ o∈K := by
    rcases D.b15_adjacent_six_short_ear_single_endpoint hB hq t (by omega) hcap with h|h
    · exact ⟨c,by simp,h.1⟩
    · exact ⟨advance c 2,by simp,h.2⟩
  have hleft : D.supportOwner (previous D.centralBoundary i)∈K := by
    obtain ⟨o,ho,hK⟩:=some_endpoint a ha
    rw [hei] at ho
    rcases Finset.mem_insert.mp ho with h|h
    · exact h ▸ hK
    · rw [Finset.mem_singleton] at h
      exact (hshared (h ▸ hK)).elim
  have hright : D.supportOwner (finRotate D.centralBoundary.size i)∈K := by
    obtain ⟨o,ho,hK⟩:=some_endpoint b hb
    rw [hej] at ho
    rcases Finset.mem_insert.mp ho with h|h
    · exact (hshared (h ▸ hK)).elim
    · rw [Finset.mem_singleton] at h
      exact h ▸ hK
  have houterLeft : previous D.centralBoundary i=t ∨
      previous D.centralBoundary i=finRotate D.centralBoundary.size t := by
    have hh:=support_in_pair (previous D.centralBoundary i) hleft
    rw [next_previous] at hh
    rcases hh with h|h|h|h
    · exact Or.inl h.symm
    · rw [h,hi] at ht;omega
    · exact Or.inr h.symm
    · rw [h,hi] at htn;omega
  have houterRight : finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)=t ∨
      finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i)=
        finRotate D.centralBoundary.size t := by
    rcases support_in_pair (finRotate D.centralBoundary.size i) hright with h|h|h|h
    · rw [h,hni] at ht;omega
    · exact Or.inl h.symm
    · rw [h,hni] at htn;omega
    · exact Or.inr h.symm
  have hsep:=D.two_unit_outer_fans_separated hsize i
  rcases houterLeft with hl|hl <;> rcases houterRight with hr|hr
  · exact hsep.1 (hl.trans hr.symm)
  · exact hsep.2.1 ((congrArg (finRotate D.centralBoundary.size) hl).trans hr.symm)
  · exact hsep.2.2 ((congrArg (finRotate D.centralBoundary.size) hr).trans hl.symm)
  · exact hsep.1 (hl.trans hr.symm)

theorem b15_two_cap_seven_wheel_adjacent_fan_sum_le_five
    (hB : D.B=15) (hc : D.capCount=2) (hd : D.rootDegree=7)
    (i : Fin D.centralBoundary.size) :
    D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)≤5 := by
  have hi:=D.b15_two_cap_seven_wheel_fan_le_three hB hc hd i
  have hj:=D.b15_two_cap_seven_wheel_fan_le_three hB hc hd
    (finRotate D.centralBoundary.size i)
  by_contra hn
  exact D.b15_two_cap_seven_wheel_no_adjacent_three hB hc hd i (by omega) (by omega)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
