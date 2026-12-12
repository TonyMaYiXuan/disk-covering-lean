module

public import DiskCovering.N22.Lower.Classification.OriginWinding
public import DiskCovering.N22.Lower.Classification.BoundaryBounds
public import DiskCovering.N22.Lower.Residual.ScalarBudget

@[expose] public section

/-!
Actual support owners and the complete circular arc budget.

The image of the support map is enumerated once.  Its complement is also
enumerated, so a repeated support owner never spends its arc twice and an
unused boundary owner never disappears from the total budget.  Both lists
are restrictions of the one physical boundary-cycle arc function.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open scoped BigOperators
noncomputable section

private theorem sum_finset_enumeration {α : Type*} [DecidableEq α]
    (S : Finset α) {n : ℕ} (e : ↥S ≃ Fin n) (f : α → ℝ) :
    (∑ i : Fin n, f (e.symm i).val) = ∑ j ∈ S, f j := by
  classical
  apply Finset.sum_bij (fun i _ => (e.symm i).val)
  · intro i _
    exact (e.symm i).property
  · intro i _ j _ hij
    exact e.symm.injective (Subtype.ext hij)
  · intro j hj
    refine ⟨e ⟨j,hj⟩, Finset.mem_univ _, ?_⟩
    simp
  · intro i _
    rfl

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def supportOwners : Finset (Fin D.B) :=
  Finset.univ.image (fun i => (C.support i).owner)

def K : ℕ := C.supportOwners.card

theorem mem_supportOwners (o : Fin D.B) :
    o ∈ C.supportOwners ↔ ∃ i, (C.support i).owner = o := by
  simp [supportOwners]

theorem used_count_le_edges : C.K ≤ C.cycle.length := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin C.cycle.length)))
    (f := fun i => (C.support i).owner)
  simpa [K, supportOwners] using h

theorem used_count_le_boundary : C.K ≤ D.B := by
  have h := Finset.card_le_univ C.supportOwners
  simpa [K] using h

theorem used_count_pos : 0 < C.K := by
  apply Finset.card_pos.mpr
  let i : Fin C.cycle.length := ⟨0, C.cycle.length_pos⟩
  exact ⟨(C.support i).owner, (C.mem_supportOwners _).mpr ⟨i, rfl⟩⟩

def omittedOwners : Finset (Fin D.B) := Finset.univ \ C.supportOwners

theorem omitted_card : C.omittedOwners.card = D.B-C.K := by
  rw [omittedOwners, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [K]

def usedOwner (i : Fin C.K) : Fin D.B :=
  (C.supportOwners.equivFin.symm i).val

def omittedOwner (i : Fin (D.B-C.K)) : Fin D.B :=
  ((Finset.equivFinOfCardEq C.omitted_card).symm i).val

theorem usedOwner_mem (i : Fin C.K) : C.usedOwner i ∈ C.supportOwners :=
  (C.supportOwners.equivFin.symm i).property

theorem omittedOwner_mem (i : Fin (D.B-C.K)) :
    C.omittedOwner i ∈ C.omittedOwners :=
  ((Finset.equivFinOfCardEq C.omitted_card).symm i).property

theorem usedOwner_injective : Function.Injective C.usedOwner := by
  intro i j hij
  exact C.supportOwners.equivFin.symm.injective (Subtype.ext hij)

theorem omittedOwner_injective : Function.Injective C.omittedOwner := by
  intro i j hij
  exact (Finset.equivFinOfCardEq C.omitted_card).symm.injective (Subtype.ext hij)

theorem support_owner_used (i : Fin C.cycle.length) :
    ∃ j : Fin C.K, C.usedOwner j = (C.support i).owner := by
  have hi := (C.mem_supportOwners _).mpr ⟨i, rfl⟩
  refine ⟨C.supportOwners.equivFin ⟨(C.support i).owner, hi⟩, ?_⟩
  simp [usedOwner]

theorem usedOwner_has_support (j : Fin C.K) :
    ∃ i, (C.support i).owner = C.usedOwner j :=
  (C.mem_supportOwners _).mp (C.usedOwner_mem j)

theorem omittedOwner_has_no_support (j : Fin (D.B-C.K)) :
    ∀ i, (C.support i).owner ≠ C.omittedOwner j := by
  intro i hi
  exact (Finset.mem_sdiff.mp (C.omittedOwner_mem j)).2
    ((C.mem_supportOwners _).mpr ⟨i, hi⟩)

theorem used_omitted_disjoint (i : Fin C.K) (j : Fin (D.B-C.K)) :
    C.usedOwner i ≠ C.omittedOwner j := by
  intro hij
  have hi := C.usedOwner_mem i
  rw [hij] at hi
  exact (Finset.mem_sdiff.mp (C.omittedOwner_mem j)).2 hi

theorem actual_arc_partition_sum :
    (∑ i : Fin C.K, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i)) +
      (∑ j : Fin (D.B-C.K), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.omittedOwner j)) = 1 := by
  have hu : (∑ i : Fin C.K, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i)) =
      ∑ j ∈ C.supportOwners, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j := by
    unfold usedOwner K
    exact sum_finset_enumeration C.supportOwners C.supportOwners.equivFin (Energy.Analytic.RadialStrictVoronoiCover.arc D)
  have ho : (∑ j : Fin (D.B-C.K), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.omittedOwner j)) =
      ∑ j ∈ C.omittedOwners, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j := by
    unfold omittedOwner
    exact sum_finset_enumeration C.omittedOwners
      (Finset.equivFinOfCardEq C.omitted_card) (Energy.Analytic.RadialStrictVoronoiCover.arc D)
  rw [hu, ho]
  have hs : (∑ j ∈ C.omittedOwners, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j) =
      (∑ j, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j) - ∑ j ∈ C.supportOwners, (Energy.Analytic.RadialStrictVoronoiCover.arc D) j := by
    exact Finset.sum_sdiff_eq_sub (Finset.subset_univ C.supportOwners)
  rw [hs, (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  ring

/-- This is the scalar budget used by B15 and D1--D4, with every real arc
transported from its original physical owner.  Its cycle has the proved angular resource at the target origin.
-/
def arcPartition : DiskCovering.N22.Lower.Residual.ArcPartition D.B C.K where
  used_le := C.used_count_le_boundary
  usedArc := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i)
  omittedArc := fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.omittedOwner j)
  used_nonneg := fun i => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
  used_le_cap := fun i => by
    have h := (D.arc_lt_cap (C.usedOwner i)).le
    norm_num [DiskCovering.N22.Lower.Residual.arcCap, boundaryArcCap] at h ⊢
    exact h
  omitted_nonneg := fun j => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
  omitted_le_cap := fun j => by
    have h := (D.arc_lt_cap (C.omittedOwner j)).le
    norm_num [DiskCovering.N22.Lower.Residual.arcCap, boundaryArcCap] at h ⊢
    exact h
  sum_one := C.actual_arc_partition_sum

theorem arcPartition_used (i : Fin C.K) :
    C.arcPartition.usedArc i = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i) := rfl

theorem arcPartition_omitted (j : Fin (D.B-C.K)) :
    C.arcPartition.omittedArc j = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.omittedOwner j) := rfl

/-- The omitted-owner resource lower bound is now a theorem about the
actual selected cycle, not an independent list of arc variables. -/
theorem actual_used_arc_lower :
    1 - ((D.B-C.K : ℕ) : ℝ)*DiskCovering.N22.Lower.Residual.arcCap ≤
      ∑ i : Fin C.K, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i) :=
  C.arcPartition.used_sum_lower

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
