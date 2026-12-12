module

public import DiskCovering.N23.Lower.Classification.FanPaths
public import DiskCovering.N23.Lower.Classification.CentralCycle
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList

@[expose] public section

/-! Zero fans and repeated physical supports. Every zero fan joins its
two neighboring rim edges to the same original owner. The actual capacity
bound makes that two-element set the complete support fiber. Distinct
zero fans therefore inject into distinct repeated owners. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem fan_zero_iff_support_repeat (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) :
    D.fanLength i = 0 ↔
      D.supportOwner (previous D.centralBoundary i) = D.supportOwner i := by
  constructor
  · intro hi
    have he : (0 : Fin (D.fanLength i+1)) = Fin.last (D.fanLength i) := by
      apply Fin.ext
      simp only [Fin.val_zero,Fin.val_last,hi]
    rw [← D.fanOwner_first hq i,he,D.fanOwner_last]
  · intro he
    have h0 : D.fanOwner hq i 0 = D.fanOwner hq i (Fin.last (D.fanLength i)) := by
      rw [D.fanOwner_first,D.fanOwner_last]
      exact he
    have hidx := congrArg Fin.val (D.fanOwner_injective hq i h0)
    simpa only [Fin.val_zero,Fin.val_last] using hidx.symm

theorem previous_ne_self (i : Fin D.centralBoundary.size) :
    previous D.centralBoundary i ≠ i := by
  intro he
  have hn := congrArg (finRotate D.centralBoundary.size) he
  rw [next_previous] at hn
  exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have h := D.centralBoundary.size_ge_three; omega) i hn.symm

def centralSupportSlot (i : Fin D.centralBoundary.size) : Fin D.centralAngularCycle.K :=
  Classical.choose (D.centralAngularCycle.support_owner_used i)

theorem centralSupportSlot_spec (i : Fin D.centralBoundary.size) :
    D.centralAngularCycle.usedOwner (D.centralSupportSlot i) = D.supportOwner i := by
  have h := Classical.choose_spec (D.centralAngularCycle.support_owner_used i)
  exact h.trans (D.centralAngularCycle_support i)

theorem zero_support_fiber (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 0) :
    (D.centralAngularCycle.supportFiber (D.centralSupportSlot i) :
        Finset (Fin D.centralBoundary.size)) =
      {previous D.centralBoundary i,i} := by
  have he := (D.fan_zero_iff_support_repeat hq i).mp hi
  let F : Finset (Fin D.centralBoundary.size) :=
    D.centralAngularCycle.supportFiber (D.centralSupportSlot i)
  change F = {previous D.centralBoundary i, i}
  have hsub : {previous D.centralBoundary i,i} ⊆ F := by
    intro k hk
    apply (D.centralAngularCycle.mem_supportFiber k _).mpr
    rw [show (D.centralAngularCycle.support k).owner = D.supportOwner k from
      D.centralAngularCycle_support k, D.centralSupportSlot_spec]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact he
    · rfl
  have hp : ({previous D.centralBoundary i,i} : Finset (Fin D.centralBoundary.size)).card = 2 := by
    simp [D.previous_ne_self i]
  have hc : F.card ≤ 2 := D.centralAngularCycle.actual_multiplicity_le_two (D.centralSupportSlot i)
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hp]; exact hc)).symm

theorem zero_support_repeated (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 0) :
    D.centralSupportSlot i ∈ D.centralAngularCycle.repeatedOwners := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  let F : Finset (Fin D.centralBoundary.size) :=
    D.centralAngularCycle.supportFiber (D.centralSupportSlot i)
  change 2 ≤ F.card
  have hf : F = {previous D.centralBoundary i,i} := D.zero_support_fiber hq i hi
  rw [hf]
  simp [D.previous_ne_self i]

theorem zero_support_injective (hq : D.outsideCentral.card = 0)
    {i j : Fin D.centralBoundary.size} (hi : D.fanLength i = 0)
    (hj : D.fanLength j = 0) (he : D.centralSupportSlot i = D.centralSupportSlot j) : i = j := by
  have hp : ({previous D.centralBoundary i,i} : Finset (Fin D.centralBoundary.size)) =
      {previous D.centralBoundary j,j} := by
    have hfi := D.zero_support_fiber hq i hi
    have hfj := D.zero_support_fiber hq j hj
    exact hfi.symm.trans ((congrArg D.centralAngularCycle.supportFiber he).trans hfj)
  have him : i ∈ ({previous D.centralBoundary j,j} : Finset (Fin D.centralBoundary.size)) := by
    rw [← hp]
    simp
  have hjm : j ∈ ({previous D.centralBoundary i,i} : Finset (Fin D.centralBoundary.size)) := by
    rw [hp]
    simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at him hjm
  rcases him with he₁ | he₁
  · rcases hjm with he₂ | he₂
    · have hn₁ : finRotate D.centralBoundary.size i = j := by rw [he₁,next_previous]
      have hn₂ : finRotate D.centralBoundary.size j = i := by rw [he₂,next_previous]
      exact (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne D.centralBoundary.size_ge_three i
        (by rw [hn₁,hn₂])).elim
    · exact he₂.symm
  · exact he₁

def zeroFans : Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i => D.fanLength i = 0)

theorem zero_fan_count_le_two (hq : D.outsideCentral.card = 0) : D.zeroFans.card ≤ 2 := by
  let f : {i // i ∈ D.zeroFans} → {j // j ∈ D.centralAngularCycle.repeatedOwners} :=
    fun i => ⟨D.centralSupportSlot i.val,
      D.zero_support_repeated hq i.val (Finset.mem_filter.mp i.property).2⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact D.zero_support_injective hq (Finset.mem_filter.mp i.property).2
      (Finset.mem_filter.mp j.property).2 (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hcard
  exact hcard.trans D.centralAngularCycle.actual_repeated_count_le_two

theorem no_adjacent_zero_fans (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 0) :
    D.fanLength (finRotate D.centralBoundary.size i) ≠ 0 := by
  intro hj
  have he : D.supportOwner i =
      D.supportOwner (finRotate D.centralBoundary.size i) := by
    have h := (D.fan_zero_iff_support_repeat hq _).mp hj
    simpa only [previous,Equiv.symm_apply_apply] using h
  have hs : D.centralSupportSlot i =
      D.centralSupportSlot (finRotate D.centralBoundary.size i) := by
    apply D.centralAngularCycle.usedOwner_injective
    rw [D.centralSupportSlot_spec,D.centralSupportSlot_spec]
    exact he
  have hn := D.zero_support_injective hq hi hj hs
  exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne
    (by have h := D.centralBoundary.size_ge_three; omega) i hn.symm

/-- If every fan has a face, its first outer edge gives an injective
physical representative for the preceding support. -/
theorem support_injective_of_positive_fans (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (hf : ∀ i, 0 < D.fanLength i) :
    Function.Injective D.supportOwner := by
  intro i j he
  let ni := finRotate D.centralBoundary.size i
  let nj := finRotate D.centralBoundary.size j
  let ki : Fin (D.fanLength ni) := ⟨0,hf ni⟩
  let kj : Fin (D.fanLength nj) := ⟨0,hf nj⟩
  have he' : D.fanPosition hq ⟨ni,ki⟩ = D.fanPosition hq ⟨nj,kj⟩ := by
    change D.fanOwner hq ni ki.castSucc = D.fanOwner hq nj kj.castSucc
    have hki : ki.castSucc = 0 := Fin.ext rfl
    have hkj : kj.castSucc = 0 := Fin.ext rfl
    rw [hki,hkj,D.fanOwner_first,D.fanOwner_first]
    simpa only [ni,nj,previous,Equiv.symm_apply_apply] using he
  have h := congrArg Sigma.fst (D.fanPosition_injective hq hc he')
  exact (finRotate D.centralBoundary.size).injective h

theorem exists_zero_of_support_not_injective (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (hn : ¬ Function.Injective D.supportOwner) :
    ∃ i, D.fanLength i = 0 := by
  by_contra he
  push Not at he
  exact hn (D.support_injective_of_positive_fans hq hc (fun i => Nat.pos_of_ne_zero (he i)))

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
