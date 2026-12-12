module

public import DiskCovering.N27.Lower.Classification.Bundle01
meta import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Classification.Bundle00
meta import DiskCovering.N27.Lower.Classification.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.N27.Root (upperRadius_pos upperRadius_lt_quarter upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def edgeOwner : Fin D.size → Fin C.owners.card := C.boundarySupportOwner D

def chosenEdge (o : Fin C.owners.card) : Fin D.size :=
  if h : o ∈ used (C.edgeOwner D) then (Finset.mem_image.mp h).choose
  else ⟨0, by have := D.size_ge_three; omega⟩

theorem chosenEdge_spec {o : Fin C.owners.card} (h : o ∈ used (C.edgeOwner D)) :
    C.edgeOwner D (C.chosenEdge D o) = o := by
  simp only [chosenEdge, dite_eq_left h]
  exact (Finset.mem_image.mp h).choose_spec.2

def centralCharge (o : Fin C.owners.card) : ℝ :=
  if o ∈ used (C.edgeOwner D) then
    if 2 ≤ multiplicity (C.edgeOwner D) o then C.multipleSupportCapacity o
    else C.singleSupportCapacity o
  else 0

def chargeCenter (o : Fin C.owners.card) : ℝ :=
  if 2 ≤ multiplicity (C.edgeOwner D) o then
    DiskCovering.Geometry.CentralPatch.DiskRayCone.center (C.centers (C.ownerEnumeration o))
  else DiskCovering.Geometry.CentralPatch.DiskRayCone.center (C.supportWitness D (C.chosenEdge D o))

theorem centralCharge_width_mem (o : Fin C.owners.card) :
    C.centralCharge D o / Real.pi ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [centralCharge]
  split_ifs with ho hm
  · have hd := (C.ownerRadial_mem o).1
    have hd0 : 0 < C.ownerRadial o := by linarith [upperRadius_lt_quarter]
    change DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture (2*upperRadius) (C.ownerRadial o) ∈ Set.Icc (0 : ℝ) 1
    exact ⟨DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture_nonneg (by linarith [upperRadius_pos]) hd0,
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture_le_half _ _).trans (by norm_num)⟩
  · have hd := (C.ownerRadial_mem o).1
    have hd0 : 0 < C.ownerRadial o - upperRadius := by linarith [upperRadius_lt_quarter]
    change DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture upperRadius (C.ownerRadial o - upperRadius) ∈ Set.Icc (0 : ℝ) 1
    exact ⟨DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture_nonneg upperRadius_pos.le hd0,
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture_le_half _ _).trans (by norm_num)⟩
  · simp

theorem chargeCenter_mem (o : Fin C.owners.card) :
    C.chargeCenter D o ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [chargeCenter]
  split_ifs <;> exact DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _

theorem central_direction_cover (t : ℝ) :
    ∃ o : Fin C.owners.card, DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap
      (C.chargeCenter D o) (C.centralCharge D o / Real.pi) t := by
  obtain ⟨i,a,ha,ha1,s,hs,hray⟩ :=
    C.actualShell_ray_hit D (boundaryPoint t) (boundaryPoint_sqNorm t)
  let o := C.edgeOwner D i
  have ho : o ∈ used (C.edgeOwner D) := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  by_cases hm : 2 ≤ multiplicity (C.edgeOwner D) o
  · refine ⟨o,?_⟩
    have hcap := C.support_multiple_ray_cap D i ha ha1 hs hray
    simp only [chargeCenter, centralCharge, ite_eq_left ho, ite_eq_left hm]
    change DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap
      (DiskCovering.Geometry.CentralPatch.DiskRayCone.center (C.centers (C.ownerEnumeration (C.boundarySupportOwner D i))))
      (C.multipleSupportCapacity (C.boundarySupportOwner D i) / Real.pi) t
    rw [C.boundarySupportOwner_label D i]
    exact hcap
  · have hpos := multiplicity_pos (C.edgeOwner D) ho
    have hone : multiplicity (C.edgeOwner D) o = 1 := by omega
    have hi : i ∈ Finset.univ.filter (fun j => C.edgeOwner D j = o) := by simp [o]
    have hj : C.chosenEdge D o ∈ Finset.univ.filter (fun j => C.edgeOwner D j = o) := by
      simp [C.chosenEdge_spec D ho]
    have hcard : (Finset.univ.filter (fun j => C.edgeOwner D j = o)).card ≤ 1 := by
      simpa [DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity] using hone.le
    have hij : i = C.chosenEdge D o := Finset.card_le_one.mp hcard i hi _ hj
    refine ⟨o,?_⟩
    have hcap := C.support_single_ray_cap D i ha ha1 hs hray
    simp only [chargeCenter, centralCharge, ite_eq_left ho, ite_eq_right hm]
    rw [← hij]
    exact hcap

theorem centralCharge_sum : Real.pi ≤ ∑ o ∈ used (C.edgeOwner D), C.centralCharge D o := by
  have h := DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths
    (C.chargeCenter D) (fun o => C.centralCharge D o / Real.pi)
    (C.chargeCenter_mem D) (C.centralCharge_width_mem D)
    (fun t _ => C.central_direction_cover D t)
  rw [← Finset.sum_div] at h
  have h' : Real.pi ≤ ∑ o : Fin C.owners.card, C.centralCharge D o :=
    by simpa using (le_div_iff₀ Real.pi_pos).mp h
  have he : (∑ o ∈ used (C.edgeOwner D), C.centralCharge D o) =
      ∑ o : Fin C.owners.card, C.centralCharge D o := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro o _ ho
    simp [centralCharge,ho]
  rwa [he]

theorem footprint_upper (d : ℝ) (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    DiskCovering.N27.Lower.Classification.SupportPrices.footprint d ≤ 233/1000 := by
  obtain ⟨i,hi⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.exists_cell hd
  have hb := (DiskCovering.N27.Lower.Classification.SupportPrices.cell_enclosures hi).2.2
  have hc : ∀ i : Fin 512, (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta ≤ 233/1000 := by native_decide
  have hcR : ((DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta : ℝ) ≤ ((233/1000 : ℚ) : ℝ) := by
    exact_mod_cast hc i
  norm_num at hcR
  exact hb.trans hcR

theorem actual_paid_bound :
    (9 / 5) * Real.pi <
      (((used (C.edgeOwner D)).card : ℝ) - (repeated (C.edgeOwner D)).card) * (107 / 200) +
        (repeated (C.edgeOwner D)).card * (73 / 100) +
        (4 / 5) * ((C.owners.card : ℝ) - (used (C.edgeOwner D)).card) * (233 / 1000) := by
  apply paid_bound_of_pointwise (C.edgeOwner D) (C.centralCharge D) C.ownerHalfAngle
    (C.centralCharge_sum D)
  · rw [C.ownerHalfAngle_sum]
  · intro o
    exact (C.ownerHalfAngle_le_footprint o).trans (footprint_upper _ (C.ownerRadial_mem o))
  · intro o ho hm
    have hn : ¬2 ≤ multiplicity (C.edgeOwner D) o := by omega
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.single_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    simp only [centralCharge,ite_eq_left ho,ite_eq_right hn]
    change DiskCovering.N27.Lower.Classification.SupportPrices.singleCapacity (C.ownerRadial o) + (4/5)*C.ownerHalfAngle o < 107/200
    linarith
  · intro o ho hm
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.multiple_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    simp only [centralCharge,ite_eq_left ho,ite_eq_left hm]
    change DiskCovering.N27.Lower.Classification.SupportPrices.multipleCapacity (C.ownerRadial o) + (4/5)*C.ownerHalfAngle o < 73/100
    linarith

/-- The real face-support labels are pairwise distinct in the fourteen-owner,
nine-shell case. Both cardinality hypotheses describe the actual competitor. -/
theorem nine_shell_physical_support_injective
    (hk : D.size = 9) (hb : C.owners.card = 14) : Function.Injective D.support := by
  have hp := C.actual_paid_bound D
  have hi : Function.Injective (C.edgeOwner D) := by
    exact nine_shell_support_injective_of_card (C.edgeOwner D) hk hb hp
  intro i j hij
  apply hi
  dsimp [edgeOwner, boundarySupportOwner]
  congr 1
  exact Subtype.ext hij


/-- The boundary construction is instantiated from the actual nine-shell
and fourteen-owner counts; no boundary or price datum is supplied. -/
theorem fourteen_owner_nine_shell_support_injective
    (hk : C.interfaceShell.card = 9) (hb : C.owners.card = 14) :
    Function.Injective (C.boundary_of_nine_shell (by omega)).support := by
  let D := C.boundary_of_nine_shell (by omega : 9 ≤ C.interfaceShell.card)
  have hsize : D.size = 9 := by
    rw [D.size_eq_shell_card]
    exact hk
  exact C.nine_shell_physical_support_injective D hsize hb

theorem nine_shell_of_boundary (D : Data C.centers C.block)
    (hb : C.owners.card ≤ 15) :
    9 ≤ C.interfaceShell.card := by
  have hsize := nine_edges_of_paid_bound (C.edgeOwner D) hb (C.actual_paid_bound D)
  rw [D.size_eq_shell_card] at hsize
  exact hsize

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
