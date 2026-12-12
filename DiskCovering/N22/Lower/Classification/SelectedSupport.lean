module

public import DiskCovering.N22.Lower.Classification.ActualCapacity

@[expose] public section

/-!
The actual owner budget of any selected edge subfamily.

Every owner and every arc is selected from the original boundary cycle.
The complement retains all unused arcs.  If the selected edges still meet
every ray, the genuine F/G cone theorem gives the same scalar census with
the number of selected edges.  Applying this to positive edges proves the
strictly positive polar orientation required in D1 and D3.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (blend cross length sqNorm vsmul)

open scoped BigOperators
noncomputable section

private theorem selected_sum_enumeration {α : Type*} [DecidableEq α]
    (S : Finset α) {n : ℕ} (e : ↥S ≃ Fin n) (f : α → ℝ) :
    (∑ i : Fin n, f (e.symm i).val)=∑ j∈S, f j := by
  classical
  apply Finset.sum_bij (fun i _ => (e.symm i).val)
  · intro i _; exact (e.symm i).property
  · intro i _ j _ hij; exact e.symm.injective (Subtype.ext hij)
  · intro j hj
    refine ⟨e ⟨j,hj⟩,Finset.mem_univ _,?_⟩
    simp
  · intro i _; rfl

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def selectedOwners (S : Finset (Fin C.cycle.length)) : Finset (Fin D.B) :=
  S.image (fun i => (C.support i).owner)

def selectedK (S : Finset (Fin C.cycle.length)) : ℕ := (C.selectedOwners S).card

def selectedOwner (S : Finset (Fin C.cycle.length)) (j : Fin (C.selectedK S)) : Fin D.B :=
  ((C.selectedOwners S).equivFin.symm j).val

theorem selectedOwner_mem (S : Finset (Fin C.cycle.length)) (j : Fin (C.selectedK S)) :
    C.selectedOwner S j ∈ C.selectedOwners S :=
  ((C.selectedOwners S).equivFin.symm j).property

theorem selectedOwner_injective (S : Finset (Fin C.cycle.length)) :
    Function.Injective (C.selectedOwner S) := by
  intro i j hij
  exact (C.selectedOwners S).equivFin.symm.injective (Subtype.ext hij)

theorem selectedOwner_has_support (S : Finset (Fin C.cycle.length))
    (j : Fin (C.selectedK S)) :
    ∃ i∈S, (C.support i).owner=C.selectedOwner S j :=
  Finset.mem_image.mp (C.selectedOwner_mem S j)

theorem selected_support_has_owner (S : Finset (Fin C.cycle.length))
    (i : Fin C.cycle.length) (hi : i∈S) :
    ∃ j : Fin (C.selectedK S), C.selectedOwner S j=(C.support i).owner := by
  have hm : (C.support i).owner ∈ C.selectedOwners S :=
    Finset.mem_image.mpr ⟨i,hi,rfl⟩
  refine ⟨(C.selectedOwners S).equivFin ⟨(C.support i).owner,hm⟩,?_⟩
  simp [selectedOwner]

theorem selectedK_le_boundary (S : Finset (Fin C.cycle.length)) : C.selectedK S ≤ D.B := by
  have h := Finset.card_le_univ (C.selectedOwners S)
  simpa [selectedK] using h

theorem selectedK_le_edges (S : Finset (Fin C.cycle.length)) : C.selectedK S ≤ S.card :=
  Finset.card_image_le

def selectedOmittedOwners (S : Finset (Fin C.cycle.length)) : Finset (Fin D.B) :=
  Finset.univ \ C.selectedOwners S

theorem selectedOmitted_card (S : Finset (Fin C.cycle.length)) :
    (C.selectedOmittedOwners S).card=D.B-C.selectedK S := by
  rw [selectedOmittedOwners, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [selectedK]

def selectedOmittedOwner (S : Finset (Fin C.cycle.length))
    (j : Fin (D.B-C.selectedK S)) : Fin D.B :=
  ((Finset.equivFinOfCardEq (C.selectedOmitted_card S)).symm j).val

theorem selected_arc_sum (S : Finset (Fin C.cycle.length)) :
    (∑ j : Fin (C.selectedK S), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.selectedOwner S j)) +
      (∑ j : Fin (D.B-C.selectedK S), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.selectedOmittedOwner S j))=1 := by
  have ho := selected_sum_enumeration (C.selectedOmittedOwners S)
    (Finset.equivFinOfCardEq (C.selectedOmitted_card S)) (Energy.Analytic.RadialStrictVoronoiCover.arc D)
  have hu' : (∑ j : Fin (C.selectedK S), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.selectedOwner S j)) =
      ∑ o ∈ C.selectedOwners S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    exact selected_sum_enumeration (n := C.selectedK S)
      (C.selectedOwners S) (C.selectedOwners S).equivFin (Energy.Analytic.RadialStrictVoronoiCover.arc D)
  have ho' : (∑ j : Fin (D.B-C.selectedK S), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.selectedOmittedOwner S j)) =
      ∑ o ∈ C.selectedOmittedOwners S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    simpa only [selectedOmittedOwner] using ho
  rw [hu',ho']
  have hs : (∑ o∈C.selectedOmittedOwners S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=
      (∑ o, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-∑ o∈C.selectedOwners S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _)
  rw [hs,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  ring

def selectedArcPartition (S : Finset (Fin C.cycle.length)) :
    DiskCovering.N22.Lower.Residual.ArcPartition D.B (C.selectedK S) where
  used_le := C.selectedK_le_boundary S
  usedArc := fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.selectedOwner S j)
  omittedArc := fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.selectedOmittedOwner S j)
  used_nonneg := fun j => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
  used_le_cap := fun j => by
    have h := (D.arc_lt_cap (C.selectedOwner S j)).le
    norm_num [DiskCovering.N22.Lower.Residual.arcCap,boundaryArcCap] at h ⊢
    exact h
  omitted_nonneg := fun j => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
  omitted_le_cap := fun j => by
    have h := (D.arc_lt_cap (C.selectedOmittedOwner S j)).le
    norm_num [DiskCovering.N22.Lower.Residual.arcCap,boundaryArcCap] at h ⊢
    exact h
  sum_one := C.selected_arc_sum S

def selectedFiber (S : Finset (Fin C.cycle.length)) (j : Fin (C.selectedK S)) :
    Finset (Fin C.cycle.length) := S.filter (fun i => (C.support i).owner=C.selectedOwner S j)

def selectedMultiplicity (S : Finset (Fin C.cycle.length)) (j : Fin (C.selectedK S)) : ℕ :=
  (C.selectedFiber S j).card

theorem selectedMultiplicity_positive (S : Finset (Fin C.cycle.length))
    (j : Fin (C.selectedK S)) : 1 ≤ C.selectedMultiplicity S j := by
  obtain ⟨i,hi,ho⟩ := C.selectedOwner_has_support S j
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ho⟩⟩

theorem selectedMultiplicity_sum (S : Finset (Fin C.cycle.length)) :
    (∑ j : Fin (C.selectedK S), C.selectedMultiplicity S j)=S.card := by
  classical
  have hcard (j : Fin (C.selectedK S)) : C.selectedMultiplicity S j=
      ∑ i∈S, if (C.support i).owner=C.selectedOwner S j then (1 : ℕ) else 0 := by
    unfold selectedMultiplicity selectedFiber
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have hrow (i : Fin C.cycle.length) (hi : i∈S) :
      (∑ j : Fin (C.selectedK S), if (C.support i).owner=C.selectedOwner S j
        then (1 : ℕ) else 0)=1 := by
    obtain ⟨j,hj⟩ := C.selected_support_has_owner S i hi
    have hiff (k : Fin (C.selectedK S)) :
        (C.support i).owner=C.selectedOwner S k ↔ k=j := by
      constructor
      · intro h
        exact C.selectedOwner_injective S (h.symm.trans hj.symm)
      · rintro rfl
        exact hj.symm
    simp only [hiff]
    simp
  calc
    _ = ∑ j : Fin (C.selectedK S), ∑ i∈S,
        if (C.support i).owner=C.selectedOwner S j then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun j _ => hcard j)
    _ = ∑ i∈S, ∑ j : Fin (C.selectedK S),
        if (C.support i).owner=C.selectedOwner S j then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _i∈S, (1 : ℕ) := Finset.sum_congr rfl hrow
    _ = S.card := by simp

def selectedRepresentative (S : Finset (Fin C.cycle.length))
    (j : Fin (C.selectedK S)) : Fin C.cycle.length :=
  Classical.choose (C.selectedOwner_has_support S j)

theorem selectedRepresentative_spec (S : Finset (Fin C.cycle.length))
    (j : Fin (C.selectedK S)) : C.selectedRepresentative S j∈S ∧
      (C.support (C.selectedRepresentative S j)).owner=C.selectedOwner S j :=
  Classical.choose_spec (C.selectedOwner_has_support S j)

theorem selected_single_unique (S : Finset (Fin C.cycle.length))
    (j : Fin (C.selectedK S)) (hj : C.selectedMultiplicity S j=1)
    (i : Fin C.cycle.length) (hi : i∈S)
    (ho : (C.support i).owner=C.selectedOwner S j) : i=C.selectedRepresentative S j := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hj
  have hi' : i∈C.selectedFiber S j := Finset.mem_filter.mpr ⟨hi,ho⟩
  have hr : C.selectedRepresentative S j∈C.selectedFiber S j :=
    Finset.mem_filter.mpr (C.selectedRepresentative_spec S j)
  rw [he] at hi' hr
  exact (Finset.mem_singleton.mp hi').trans (Finset.mem_singleton.mp hr).symm

theorem selected_scalar_census (S : Finset (Fin C.cycle.length))
    (hcover : ∀ u : Point, sqNorm u=1 → ∃ i∈S, ∃ t «λ» : ℝ,
      0≤t ∧ t≤1 ∧ 0<«λ» ∧ blend t (C.edgeStart i) (C.edgeEnd i)=vsmul «λ» u) :
    Residual.CountClassification.Survives D.B S.card (C.selectedK S) := by
  have hcapacity := C.grouped_capacity_of_ray_cover S
    (C.selectedOwner S) (C.selectedMultiplicity S) (C.selectedRepresentative S)
    (fun j => (C.selectedRepresentative_spec S j).2)
    (C.selected_single_unique S) (C.selected_support_has_owner S) hcover
  apply Residual.ScalarReduction.survives_of_groups (C.selectedArcPartition S)
    (C.selectedMultiplicity S) (C.selectedMultiplicity_positive S)
    (C.selectedMultiplicity_sum S) (fun j => D.arc_le_arcsin_U _) hcapacity
    D.thirteen_le_boundary D.boundary_le_fifteen
  have hScard : S.card ≤ C.cycle.length := by simpa using Finset.card_le_univ S
  exact hScard.trans C.support_count_le_budget

def positiveEdges : Finset (Fin C.cycle.length) :=
  Finset.univ.filter (fun i => 0 < cross (C.edgeStart i) (C.edgeEnd i))

theorem positiveEdges_ray_cover (u : Point) (hu : sqNorm u=1) :
    ∃ i∈C.positiveEdges, ∃ t «λ» : ℝ, 0≤t ∧ t≤1 ∧ 0<«λ» ∧
      blend t (C.edgeStart i) (C.edgeEnd i)=vsmul «λ» u := by
  obtain ⟨i,hi,t,«λ»,ht0,ht1,«hλ»,hpoint⟩ := C.positive_edges_cover_every_direction u hu
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,t,«λ»,ht0,ht1,«hλ»,hpoint⟩

theorem positiveEdges_census :
    Residual.CountClassification.Survives D.B C.positiveEdges.card
      (C.selectedK C.positiveEdges) :=
  C.selected_scalar_census C.positiveEdges C.positiveEdges_ray_cover

theorem all_positive_of_thirteen_eight (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) : 0 < cross (C.edgeStart i) (C.edgeEnd i) := by
  have hc := C.positiveEdges_census
  have hcard : C.positiveEdges.card ≤ C.cycle.length := by
    simpa using Finset.card_le_univ C.positiveEdges
  have hcount : C.positiveEdges.card=C.cycle.length := by
    dsimp [Residual.CountClassification.Survives] at hc
    omega
  have heq : C.positiveEdges=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcount.ge)
  have hmem : i∈C.positiveEdges := by rw [heq]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hmem).2

theorem all_positive_of_fourteen_seven (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : 0 < cross (C.edgeStart i) (C.edgeEnd i) := by
  have hc := C.positiveEdges_census
  have hcard : C.positiveEdges.card ≤ C.cycle.length := by
    simpa using Finset.card_le_univ C.positiveEdges
  have hcount : C.positiveEdges.card=C.cycle.length := by
    dsimp [Residual.CountClassification.Survives] at hc
    omega
  have heq : C.positiveEdges=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcount.ge)
  have hmem : i∈C.positiveEdges := by rw [heq]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hmem).2

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
