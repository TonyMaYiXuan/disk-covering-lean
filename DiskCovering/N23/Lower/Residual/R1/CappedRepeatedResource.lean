module

public import DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource
public import DiskCovering.N23.Lower.Classification.R1SupportResidual

@[expose] public section

/-! Erase one occurrence of the unique repeated original owner. The seven
retained charges then name seven different physical disks. Their cap
endpoint footprints and their outside arcs are paid exactly once. -/
namespace DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
open Root (gapCap)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D) (hz : ShellNeighbors D S)

def retained (d : Charge D S) : Finset (Charge D S) := Finset.univ.erase d

def owners (d : Charge D S) : Finset (Fin D.B) :=
  (retained D S d).image (chargeOwner D S hz)

theorem collision_repeated {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d) :
    chargeOwner D S hz c ∈ selectedRepeatedOwners D S hz := by
  apply (mem_selectedRepeatedOwners D S hz _).mpr
  have hsub : ({c,d} : Finset (Charge D S)) ⊆
      selectedFiber D S hz (chargeOwner D S hz c) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with hac | ha
    · subst a
      exact (mem_selectedFiber D S hz _ c).mpr rfl
    · rw [Finset.mem_singleton] at ha
      subst a
      exact (mem_selectedFiber D S hz _ d).mpr he.symm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  exact hc

theorem collision_fiber {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d) :
    selectedFiber D S hz (chargeOwner D S hz c) = {c,d} := by
  have hsub : ({c,d} : Finset (Charge D S)) ⊆
      selectedFiber D S hz (chargeOwner D S hz c) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with hac | ha
    · subst a
      exact (mem_selectedFiber D S hz _ c).mpr rfl
    · rw [Finset.mem_singleton] at ha
      subst a
      exact (mem_selectedFiber D S hz _ d).mpr he.symm
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hne]
  exact selectedMultiplicity_le_two D S hz _

theorem retained_injective
    (hr : (selectedRepeatedOwners D S hz).card ≤ 1)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d) :
    Set.InjOn (chargeOwner D S hz) (retained D S d) := by
  intro a ha b hb hab
  by_cases heq : a = b
  · exact heq
  have hrep := collision_repeated D S hz hne he
  have habrep := collision_repeated D S hz heq hab
  have ho : chargeOwner D S hz a = chargeOwner D S hz c :=
    (Finset.card_le_one.mp hr) _ habrep _ hrep
  have hf := collision_fiber D S hz hne he
  have ham : a ∈ ({c,d} : Finset (Charge D S)) := by
    rw [←hf]
    exact (mem_selectedFiber D S hz _ a).mpr ho
  have hbm : b ∈ ({c,d} : Finset (Charge D S)) := by
    rw [←hf]
    exact (mem_selectedFiber D S hz _ b).mpr (hab.symm.trans ho)
  have had : a ≠ d := (Finset.mem_erase.mp ha).1
  have hbd : b ≠ d := (Finset.mem_erase.mp hb).1
  have hac : a = c := by
    rcases Finset.mem_insert.mp ham with h | h
    · exact h
    · exact (had (Finset.mem_singleton.mp h)).elim
  have hbc : b = c := by
    rcases Finset.mem_insert.mp hbm with h | h
    · exact h
    · exact (hbd (Finset.mem_singleton.mp h)).elim
  exact hac.trans hbc.symm

theorem owners_eq_selected {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d) :
    owners D S hz d = selectedUsedOwners D S hz := by
  ext o
  constructor
  · intro ho
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,ha⟩
  · intro ho
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp ho
    by_cases had : a = d
    · subst a
      exact Finset.mem_image.mpr
        ⟨c,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ c⟩,he.trans ha⟩
    · exact Finset.mem_image.mpr
        ⟨a,Finset.mem_erase.mpr ⟨had,Finset.mem_univ a⟩,ha⟩

theorem retained_card (hfull : Fintype.card (Charge D S) = 8)
    (d : Charge D S) : (retained D S d).card = 7 := by
  rw [retained,Finset.card_erase_of_mem (Finset.mem_univ d),Finset.card_univ,hfull]

theorem owners_card (hr : (selectedRepeatedOwners D S hz).card ≤ 1)
    (hfull : Fintype.card (Charge D S) = 8)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d) :
    (owners D S hz d).card = 7 := by
  rw [owners,Finset.card_image_iff.mpr (retained_injective D S hz hr hne he)]
  exact retained_card D S hfull d

theorem owners_supported (d : Charge D S) :
    DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.Supported (D:=D) (owners D S hz d) := by
  intro o ho
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp ho
  exact ⟨chargeEdge D S hz a,ha⟩

theorem charge_resource (E : D.B14Ear)
    (hs : D.centralShell.card = 8) (hq : D.outsideCentral.card = 0)
    (hfull : Fintype.card (Charge D S) = 8)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d) :
    1-(4+(((owners D S hz d) ∩ E.capIndices).card : ℝ))*(gapCap : ℝ) ≤
      (∑ a ∈ retained D S d,DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint E
        (owners D S hz d) (chargeOwner D S hz a))+
        DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.unused E (owners D S hz d) := by
  have hr := b14_selected_repeat_count_le_one D S E.boundary hs hq hz
  have h := DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.resource E hq (owners D S hz d)
    (owners_supported D S hz d)
  rw [owners_card D S hz hr hfull hne he] at h
  simp only [E.boundary] at h
  have hsum : (∑ o ∈ owners D S hz d,
      DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint E (owners D S hz d) o) =
      ∑ a ∈ retained D S d,DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint E
        (owners D S hz d) (chargeOwner D S hz a) := by
    unfold owners
    rw [Finset.sum_image]
    exact retained_injective D S hz hr hne he
  rw [hsum] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem charge_ledger_erase (E : D.B14Ear)
    (hs : D.centralShell.card = 8) (hq : D.outsideCentral.card = 0)
    (hfull : Fintype.card (Charge D S) = 8)
    {c d : Charge D S} (hne : c ≠ d)
    (he : chargeOwner D S hz c = chargeOwner D S hz d)
    (v cost : Charge D S → ℝ) {price correction : ℝ}
    (hp : 0 ≤ price)
    (hdemand : 1 ≤ (∑ a ∈ retained D S d,v a)+correction)
    (hprice : ∀ a ∈ retained D S d,
      v a+price*DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.endpoint E
        (owners D S hz d) (chargeOwner D S hz a) ≤ cost a) :
    1 ≤ (∑ a ∈ retained D S d,cost a)+correction+
      price*DiskCovering.N23.Lower.Residual.R1.CappedOwnerResource.unused E (owners D S hz d)+
      price*((4+(((owners D S hz d) ∩ E.capIndices).card : ℝ))*(gapCap : ℝ)-1) := by
  have hsum := Finset.sum_le_sum hprice
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hres := mul_le_mul_of_nonneg_left
    (charge_resource D S hz E hs hq hfull hne he) hp
  nlinarith only [hsum,hres,hdemand]

end
end DiskCovering.N23.Lower.Residual.R1.CappedRepeatedResource
