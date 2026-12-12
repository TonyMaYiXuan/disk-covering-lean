module

public import DiskCovering.N23.Lower.Residual.R2.CapSelection
public import DiskCovering.N23.Lower.Classification.B15SevenWheelRemaining

@[expose] public section

/-! Original cap structure after the shared-ear endpoint selection.
The middle owners of a long cap cannot support any rim edge. This
contradicts the selected endpoints of the actual short ear it contains.
Every remaining actual cap base therefore belongs to a unit fan. -/
namespace DiskCovering.N23.Lower.Residual.R2

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open Classification.StrictVoronoiCover.OriginEarStar Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section

theorem degree_six_long_cap_excludes (D : StrictVoronoiCover)
    (hB : D.B = 15) (hd : D.rootDegree = 6) {a : Fin D.B}
    (P : D.LongCap a) : False := by
  let S := D.chosenOriginStar
  let hq := (D.fifteen_owner_central_counts hB).2.2
  let hz := single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
  have hm := P.middles_missed hB hq
  have hmiss (o : Fin D.B) (ho : o ∈ D.missedFanOwners hq) :
      o ∉ Finset.univ.image (chargeOwner D S hz) := by
    intro hsel
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hsel
    exact (Finset.mem_sdiff.mp ho).2
      (hc ▸ D.support_mem_fanOwnerUnion hq (chargeEdge D S hz c))
  by_cases ht : P.diagonal = 0
  · have he : D.outerIndices P.ear = window a := by
      have h := P.face_indices 0
      simpa only [Classification.StrictVoronoiCover.LongCap.face,Matrix.cons_val_zero,Classification.B15LongCaps.shape,ht,ite_true] using h
    have ha : a ∈ D.shortEarStarts :=
      (D.mem_shortEarStarts a).mpr ⟨P.ear,P.face_outer 0,he⟩
    have hsel := degree_six_cap_endpoints_selected D S hB hd hz ha
    exact hmiss _ hm.2 hsel.2
  · have ht1 : P.diagonal = 1 := by
      have hlt := P.diagonal.isLt
      apply Fin.ext
      have hne : P.diagonal.val ≠ 0 := fun he => ht (Fin.ext he)
      omega
    have he : D.outerIndices P.ear = window (advance a 1) := by
      have h := P.face_indices 0
      simpa only [Classification.StrictVoronoiCover.LongCap.face,Matrix.cons_val_zero,Classification.B15LongCaps.shape,ht1,ite_true,ite_false,
         ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using h
    have ha : advance a 1 ∈ D.shortEarStarts :=
      (D.mem_shortEarStarts _).mpr ⟨P.ear,P.face_outer 0,he⟩
    have hsel := degree_six_cap_endpoints_selected D S hB hd hz ha
    exact hmiss _ hm.1 hsel.1

theorem no_long_caps (D : StrictVoronoiCover) (hB : D.B = 15) :
    D.longChordStarts.card = 0 := by
  rcases root_degree_six_or_seven D hB with hd | hd
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨P⟩ := D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
    exact degree_six_long_cap_excludes D hB hd P
  · exact D.b15_seven_wheel_no_long hB hd

theorem short_cap_unit_fan (D : StrictVoronoiCover) (hB : D.B = 15)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),D.fanLength i = 1 ∧
      ({a,advance a 2} : Finset (Fin D.B)) =
        {D.fanOwner (D.fifteen_owner_central_counts hB).2.2 i k.castSucc,
          D.fanOwner (D.fifteen_owner_central_counts hB).2.2 i k.succ} := by
  rcases root_degree_six_or_seven D hB with hd | hd
  · let S := D.chosenOriginStar
    let hq := (D.fifteen_owner_central_counts hB).2.2
    let hz := single_deep_shell_neighbors D S (D.fifteen_owner_central_counts hB).2.1
    apply D.short_ear_base_fan_one_of_two_selected_no_long hB hq (no_long_caps D hB)
      (Finset.univ.image (chargeOwner D S hz)) ?_ ha
    · have h := degree_six_two_selected_cap D S hB hd hz ha
      rwa [shadow_cap_card D S hz (D.b15_support_injective hB)] at h
    · intro o ho
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ho
      exact ⟨chargeEdge D S hz c,rfl⟩
  · exact D.b15_zero_repeat_short_cap_unit_fan hB hd
      (D.b15_repeated_support_count_zero hB) ha

theorem short_cap_exists (D : StrictVoronoiCover) (hB : D.B = 15)
    (hc : 0 < D.capCount) : ∃ a,a ∈ D.shortEarStarts := by
  have hl := no_long_caps D hB
  have he := D.b15_cap_count_eq hB
  have hs : 0 < D.shortEarStarts.card := by omega
  exact Finset.card_pos.mp hs

theorem short_cap_support_pair (D : StrictVoronoiCover) (hB : D.B = 15)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    ∃ i : Fin D.centralBoundary.size,D.fanLength i = 1 ∧
      ({a,advance a 2} : Finset (Fin D.B)) =
        {D.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i),D.supportOwner i} := by
  obtain ⟨i,k,hi,hpair⟩ := short_cap_unit_fan D hB ha
  have hk : k.val = 0 := by have hk := k.isLt;omega
  have hk₀ : k.castSucc = 0 := Fin.ext hk
  have hk₁ : k.succ = Fin.last (D.fanLength i) := by
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_last,hk,hi]
  refine ⟨i,hi,?_⟩
  simpa only [hk₀,hk₁,D.fanOwner_first,D.fanOwner_last] using hpair

theorem unit_fan_exists (D : StrictVoronoiCover) (hB : D.B = 15)
    (hc : 0 < D.capCount) : ∃ i : Fin D.centralBoundary.size,D.fanLength i = 1 := by
  obtain ⟨a,ha⟩ := short_cap_exists D hB hc
  obtain ⟨i,_,hi,_⟩ := short_cap_unit_fan D hB ha
  exact ⟨i,hi⟩

end
end DiskCovering.N23.Lower.Residual.R2
