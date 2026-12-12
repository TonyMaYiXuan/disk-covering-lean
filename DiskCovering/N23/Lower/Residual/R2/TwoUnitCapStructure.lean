module

public import DiskCovering.N23.Lower.Residual.R2.CapPhase
public import DiskCovering.N23.Lower.Classification.B15TwoUnitCapSeparation

@[expose] public section

/-! The two-unit-cap collar reductions apply to both surviving root
degrees. All incidence and radial-cluster lemmas are shared with the
original seven-wheel argument; only the stronger actual cap phase
theorems supply their hypotheses here. -/
namespace DiskCovering.N23.Lower.Residual.R2

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.B15ShortEars
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section

theorem two_cap_short_count (D : StrictVoronoiCover) (hB : D.B = 15)
    (hc : D.capCount = 2) : D.shortEarStarts.card = 2 := by
  have hl := no_long_caps D hB
  have he := D.b15_cap_count_eq hB
  omega

theorem two_cap_adjacent_unit_bases (D : StrictVoronoiCover)
    (hB : D.B = 15) (hc : D.capCount = 2) :
    ∃ a b : Fin D.B,a ∈ D.shortEarStarts ∧ b ∈ D.shortEarStarts ∧ a ≠ b ∧
      ∃ i : Fin D.centralBoundary.size,
        D.fanLength i = 1 ∧ D.fanLength (finRotate D.centralBoundary.size i) = 1 ∧
        ({a,advance a 2} : Finset (Fin D.B)) =
          {D.supportOwner (previous D.centralBoundary i),D.supportOwner i} ∧
        ({b,advance b 2} : Finset (Fin D.B)) =
          {D.supportOwner i,D.supportOwner (finRotate D.centralBoundary.size i)} ∧
        window a∩window b = {D.supportOwner i} := by
  let hq := (D.fifteen_owner_central_counts hB).2.2
  let e : Fin 2 ↪o Fin D.B := D.shortEarStarts.orderEmbOfFin (two_cap_short_count D hB hc)
  have he (j : Fin 2) : e j ∈ D.shortEarStarts :=
    D.shortEarStarts.orderEmbOfFin_mem (two_cap_short_count D hB hc) j
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  obtain ⟨i,hi,hei⟩ := short_cap_support_pair D hB (he 0)
  obtain ⟨j,hj,hej⟩ := short_cap_support_pair D hB (he 1)
  have hij := D.distinct_caps_unit_fans_distinct hB (he 0) (he 1) hne hei hej
  have hmeet := short_caps_not_disjoint D hB (he 0) (he 1)
  obtain ⟨o,hoa,hob⟩ : ∃ o,o ∈ window (e 0) ∧ o ∈ window (e 1) := by
    by_contra hn
    exact hmeet (Finset.disjoint_left.mpr (fun o ha hb => hn ⟨o,ha,hb⟩))
  have ho := D.cap_common_owner_in_unit_fans hq (he 0) (he 1) hne hei hej hoa hob
  have hpos (t : Fin D.centralBoundary.size) : 0 < D.fanLength t := D.b15_all_fans_positive hB t
  rcases D.positive_intersection_from_injection hq
    (D.b15_fanPosition_injective hB hq) hpos ho.1 ho.2 with h | h | h
  · exact (hij h).elim
  · have hej' : ({e 1,advance (e 1) 2} : Finset (Fin D.B)) =
        {D.supportOwner i,D.supportOwner (finRotate D.centralBoundary.size i)} := by
      rw [←h] at hej
      simpa only [previous,Equiv.symm_apply_apply] using hej
    exact ⟨e 0,e 1,he 0,he 1,hne,i,hi,by simpa only [h] using hj,hei,hej',
      D.unit_caps_common_support hB (he 0) (he 1) hne i hei hej'⟩
  · have hei' : ({e 0,advance (e 0) 2} : Finset (Fin D.B)) =
        {D.supportOwner j,D.supportOwner (finRotate D.centralBoundary.size j)} := by
      rw [←h] at hei
      simpa only [previous,Equiv.symm_apply_apply] using hei
    exact ⟨e 1,e 0,he 1,he 0,hne.symm,j,hj,by simpa only [h] using hi,hej,hei',
      D.unit_caps_common_support hB (he 1) (he 0) hne.symm j hej hei'⟩

theorem two_cap_fan_le_three (D : StrictVoronoiCover)
    (hB : D.B = 15) (hc : D.capCount = 2) (i : Fin D.centralBoundary.size) :
    D.fanLength i ≤ 3 := by
  let hq := (D.fifteen_owner_central_counts hB).2.2
  have hle := D.fanLength_bound hq i
  rw [hB] at hle
  by_contra hn
  have hi : D.fanLength i = 4 := by omega
  obtain ⟨a,b,ha,hb,hab,_⟩ := two_cap_adjacent_unit_bases D hB hc
  have hspan := D.four_fan_two_ear_span hB hq i hi ha hb hab
  have hfour := Classification.B15FourFansCaps.long_disjoint_check
    ⟨D.B,by have h := D.boundary_le_fifteen;omega⟩ hB a b 0
    (by simpa only [Classification.B15FourFansCaps.longShortStart,ite_true] using hspan)
  apply short_caps_not_disjoint D hB ha hb
  apply Finset.disjoint_left.mpr
  intro o hoa hob
  apply Finset.disjoint_left.mp hfour ?_ hob
  rw [←Classification.B15Caps.short_window_eq] at hoa
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hoa
  exact Finset.mem_image.mpr ⟨⟨k.val,by have h := k.isLt;omega⟩,Finset.mem_univ _,hk⟩

theorem two_cap_no_adjacent_three (D : StrictVoronoiCover)
    (hB : D.B = 15) (hc : D.capCount = 2)
    (t : Fin D.centralBoundary.size) (ht : D.fanLength t = 3)
    (htn : D.fanLength (finRotate D.centralBoundary.size t) = 3) : False := by
  let hq := (D.fifteen_owner_central_counts hB).2.2
  have hsize : D.centralBoundary.size = 7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts hB).1
  obtain ⟨a,b,ha,hb,hab,i,hi,hni,hei,hej,_⟩ := two_cap_adjacent_unit_bases D hB hc
  let K := D.adjacentFanOwners hq t
  have hinj := D.b15_fanPosition_injective hB hq
  have hpos (s : Fin D.centralBoundary.size) : 0 < D.fanLength s := D.b15_all_fans_positive hB s
  have support_in_pair (e : Fin D.centralBoundary.size) (ho : D.supportOwner e ∈ K) :
      t = e ∨ t = finRotate D.centralBoundary.size e ∨
        finRotate D.centralBoundary.size t = e ∨
        finRotate D.centralBoundary.size t = finRotate D.centralBoundary.size e := by
    rcases Finset.mem_union.mp ho with ho | ho
    · rcases D.positive_support_mem_fan_indices hq hinj hpos e t ho with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases D.positive_support_mem_fan_indices hq hinj hpos e _ ho with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hshared : D.supportOwner i ∉ K := by
    intro ho
    rcases support_in_pair i ho with h | h | h | h
    · rw [h,hi] at ht;omega
    · rw [h,hni] at ht;omega
    · rw [h,hi] at htn;omega
    · rw [h,hni] at htn;omega
  have some_endpoint (c : Fin D.B) (hcap : c ∈ D.shortEarStarts) :
      ∃ o,o ∈ ({c,advance c 2} : Finset (Fin D.B)) ∧ o ∈ K := by
    rcases D.b15_adjacent_six_short_ear_single_endpoint hB hq t (by omega) hcap with h | h
    · exact ⟨c,by simp,h.1⟩
    · exact ⟨advance c 2,by simp,h.2⟩
  have hleft : D.supportOwner (previous D.centralBoundary i) ∈ K := by
    obtain ⟨o,ho,hK⟩ := some_endpoint a ha
    rw [hei] at ho
    rcases Finset.mem_insert.mp ho with h | h
    · exact h ▸ hK
    · rw [Finset.mem_singleton] at h
      exact (hshared (h ▸ hK)).elim
  have hright : D.supportOwner (finRotate D.centralBoundary.size i) ∈ K := by
    obtain ⟨o,ho,hK⟩ := some_endpoint b hb
    rw [hej] at ho
    rcases Finset.mem_insert.mp ho with h | h
    · exact (hshared (h ▸ hK)).elim
    · rw [Finset.mem_singleton] at h
      exact h ▸ hK
  have houterLeft : previous D.centralBoundary i = t ∨
      previous D.centralBoundary i = finRotate D.centralBoundary.size t := by
    have hh := support_in_pair (previous D.centralBoundary i) hleft
    rw [next_previous] at hh
    rcases hh with h | h | h | h
    · exact Or.inl h.symm
    · rw [h,hi] at ht;omega
    · exact Or.inr h.symm
    · rw [h,hi] at htn;omega
  have houterRight : finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i) = t ∨
      finRotate D.centralBoundary.size (finRotate D.centralBoundary.size i) =
        finRotate D.centralBoundary.size t := by
    rcases support_in_pair (finRotate D.centralBoundary.size i) hright with h | h | h | h
    · rw [h,hni] at ht;omega
    · exact Or.inl h.symm
    · rw [h,hni] at htn;omega
    · exact Or.inr h.symm
  have hsep := D.two_unit_outer_fans_separated hsize i
  rcases houterLeft with hl | hl <;> rcases houterRight with hr | hr
  · exact hsep.1 (hl.trans hr.symm)
  · exact hsep.2.1 ((congrArg (finRotate D.centralBoundary.size) hl).trans hr.symm)
  · exact hsep.2.2 ((congrArg (finRotate D.centralBoundary.size) hr).trans hl.symm)
  · exact hsep.1 (hl.trans hr.symm)

theorem two_cap_adjacent_fan_sum_le_five (D : StrictVoronoiCover)
    (hB : D.B = 15) (hc : D.capCount = 2) (i : Fin D.centralBoundary.size) :
    D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i) ≤ 5 := by
  have hi := two_cap_fan_le_three D hB hc i
  have hj := two_cap_fan_le_three D hB hc (finRotate D.centralBoundary.size i)
  by_contra hn
  exact two_cap_no_adjacent_three D hB hc i (by omega) (by omega)

end
end DiskCovering.N23.Lower.Residual.R2
