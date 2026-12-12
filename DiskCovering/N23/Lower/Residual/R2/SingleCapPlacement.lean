module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapWindow
public import DiskCovering.N23.Lower.Classification.B15FourFansCaps

@[expose] public section

/-! The original large fan meets the original cap. The positive
fan-position injection then places it beside the unique unit base;
there is no independent choice of a compatible fan word. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel
open scoped Classical
noncomputable section
variable {D : StrictVoronoiCover} {P : D.B15Ear} (F : SingleCapFrame P)

theorem ownerAt_mem_fan (e i : Fin 7) :
    F.ownerAt e∈D.fanOwners F.outside (F.rimIndex i) ↔ i=e ∨ i=finRotate 7 e := by
  constructor
  · intro h
    rcases D.positive_support_mem_fan_indices F.outside
      (D.b15_fanPosition_injective P.boundary F.outside)
      (fun k=>D.b15_all_fans_positive P.boundary k)
      (F.rimIndex e) (F.rimIndex i) h with h | h
    · exact Or.inl (F.rimEquiv.injective h)
    · exact Or.inr (F.rimEquiv.injective (h.trans (F.rimIndex_next e)))
  · rintro (rfl | rfl)
    · exact D.support_mem_left_fan F.outside _
    · rw [←F.rimIndex_next]
      exact D.support_mem_right_fan F.outside (F.rimIndex e)

theorem cap_tip_not_fan (i : Fin 7) : P.index 1∉D.fanOwners F.outside (F.rimIndex i) := by
  have h:=D.short_ear_tip_not_in_fan F.outside (F.rimIndex i) F.cap_start
  have he : Classification.B15ShortEars.advance (P.index 0) 1=P.index 1 := by
    exact (P.index_next 0).symm
  change Classification.B15ShortEars.advance (P.index 0) 1 ∉
    D.fanOwners F.outside (F.rimIndex i) at h
  rwa [he] at h

theorem four_fan_location (i : Fin 7) (hi : F.fan i=4) : i=1 ∨ i=6 := by
  have hmeet:=D.four_fan_meets_short_ear P.boundary F.outside (F.rimIndex i) hi F.cap_start
  rw [←P.capOwners_window] at hmeet
  obtain ⟨o,ho,ht⟩ : ∃ o,o∈D.fanOwners F.outside (F.rimIndex i) ∧ o∈P.capOwners := by
    by_contra hn
    exact hmeet (Finset.disjoint_left.mpr (fun o ho ht=>hn ⟨o,ho,ht⟩))
  have h0 : i≠0 := by intro he;subst i;rw [F.fan_zero] at hi;omega
  change o∈({P.index 0,P.index 1,P.index 2} : Finset (Fin D.B)) at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · rw [←F.ownerAt_six] at ho
    have h:=(F.ownerAt_mem_fan 6 i).mp ho
    change i=6 ∨ i=0 at h
    exact Or.inr (h.resolve_right h0)
  · exact (F.cap_tip_not_fan i ho).elim
  · rw [←F.ownerAt_zero] at ho
    have h:=(F.ownerAt_mem_fan 0 i).mp ho
    change i=0 ∨ i=1 at h
    exact Or.inl (h.resolve_left h0)

theorem four_window (i : Fin 7) (hi : F.fan i=4) :
    Nonempty (SingleCapWindow F false) := by
  rcases F.four_fan_location i hi with rfl | rfl
  · exact ⟨⟨false,hi,by intro h;cases h⟩⟩
  · exact ⟨⟨true,hi,by intro h;cases h⟩⟩

theorem adjacent_three_location (i : Fin 7)
    (hi : F.fan i=3) (hn : F.fan (finRotate 7 i)=3) : i=1 ∨ i=5 := by
  have hsum : D.fanLength (F.rimIndex i)+
      D.fanLength (finRotate D.centralBoundary.size (F.rimIndex i))=6 := by
    rw [F.rimIndex_next]
    change F.fan i+F.fan (finRotate 7 i)=6
    omega
  have hmeet:=D.b15_adjacent_six_fans_meet_short_ear P.boundary F.outside (F.rimIndex i) hsum F.cap_start
  rw [←P.capOwners_window] at hmeet
  obtain ⟨o,ho,ht⟩ : ∃ o,o∈D.adjacentFanOwners F.outside (F.rimIndex i) ∧ o∈P.capOwners := by
    by_contra hn
    exact hmeet (Finset.disjoint_left.mpr (fun o ho ht=>hn ⟨o,ho,ht⟩))
  have h0 : i≠0 := by intro he;subst i;rw [F.fan_zero] at hi;omega
  have hn0 : finRotate 7 i≠0 := by intro he;rw [he,F.fan_zero] at hn;omega
  have hpair : o∈D.fanOwners F.outside (F.rimIndex i) ∨
      o∈D.fanOwners F.outside (F.rimIndex (finRotate 7 i)) := by
    simpa only [adjacentFanOwners,Finset.mem_union,F.rimIndex_next] using ho
  change o∈({P.index 0,P.index 1,P.index 2} : Finset (Fin D.B)) at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  have hgate : ∀ j : Fin 7,j≠0 → finRotate 7 j≠0 →
      (j=6 ∨ finRotate 7 j=6 ∨ j=1 ∨ finRotate 7 j=1) → j=1 ∨ j=5 := by
    decide +kernel
  apply hgate i h0 hn0
  rcases ht with rfl | rfl | rfl
  · rw [←F.ownerAt_six] at hpair
    rcases hpair with h | h
    · exact Or.inl (((F.ownerAt_mem_fan 6 i).mp h).resolve_right h0)
    · exact Or.inr (Or.inl (((F.ownerAt_mem_fan 6 (finRotate 7 i)).mp h).resolve_right hn0))
  · exact (hpair.elim (F.cap_tip_not_fan i) (F.cap_tip_not_fan _)).elim
  · rw [←F.ownerAt_zero] at hpair
    rcases hpair with h | h
    · exact Or.inr (Or.inr (Or.inl (((F.ownerAt_mem_fan 0 i).mp h).resolve_left h0)))
    · exact Or.inr (Or.inr (Or.inr (((F.ownerAt_mem_fan 0 (finRotate 7 i)).mp h).resolve_left hn0)))

theorem adjacent_three_window (i : Fin 7)
    (hi : F.fan i=3) (hn : F.fan (finRotate 7 i)=3) :
    Nonempty (SingleCapWindow F true) := by
  rcases F.adjacent_three_location i hi hn with rfl | rfl
  · exact ⟨⟨false,hi,fun _=>hn⟩⟩
  · exact ⟨⟨true,hn,fun _=>hi⟩⟩

end
end DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
