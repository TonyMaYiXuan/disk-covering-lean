module

public import DiskCovering.N21.Lower.Classification.OriginWinding
public import DiskCovering.N21.Lower.Classification.BoundaryBounds

@[expose] public section

/-!
Actual support owners and the complete circular arc budget.

The image of the support map is enumerated once.  Its complement is also
enumerated, so a repeated support owner never spends its arc twice and an
unused boundary owner never disappears from the total budget.  Both lists
are restrictions of the one physical boundary-cycle arc function.
-/

namespace DiskCovering.N21.Lower.Classification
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

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R ≤ (upperRadius : ℝ))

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

include hR in
/-- The actual omitted labels use their own arcs once each. -/
theorem actual_used_arc_lower :
    1 - ((D.B - C.K : ℕ) : ℝ) * (boundaryArcCap : ℝ) ≤
      ∑ i : Fin C.K, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i) := by
  have ho : (∑ j : Fin (D.B - C.K), (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.omittedOwner j)) ≤
      ((D.B - C.K : ℕ) : ℝ) * (boundaryArcCap : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin (D.B - C.K), (boundaryArcCap : ℝ) :=
        Finset.sum_le_sum (fun j _ => (D.arc_lt_cap hR (C.omittedOwner j)).le)
      _ = _ := by simp
  linarith [C.actual_arc_partition_sum]

theorem three_le_length : 3 ≤ C.cycle.length := by
  apply C.cycle.length_ge_three
  · intro i hi
    exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 (i, i) hi rfl
  · intro i j hij hji
    exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 (i, j) hij hji

/-- The supporting face has one common actual witness for both endpoints
and the same physical boundary owner used in the capacity budget. -/
theorem actual_support_three_rods (i : Fin C.cycle.length) :
    sqDist (D.witness (C.support i).outside)
      (D.center (C.cycle.vertex i)) ≤ D.rho ^ 2 ∧
    sqDist (D.witness (C.support i).outside)
      (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ≤ D.rho ^ 2 ∧
    sqDist (D.witness (C.support i).outside)
      (D.center (D.boundary.owner (C.support i).owner)) ≤ D.rho ^ 2 := by
  have hl : C.cycle.vertex i ∈ (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp
  have hr : C.cycle.vertex (finRotate C.cycle.length i) ∈ (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp
  have ho : D.boundary.owner (C.support i).owner ∈ (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp
  exact ⟨D.witness_rods _ hl, D.witness_rods _ hr, D.witness_rods _ ho⟩

theorem same_physical_owner_iff (i j : Fin C.cycle.length) :
    D.center (D.boundary.owner (C.support i).owner) =
      D.center (D.boundary.owner (C.support j).owner) ↔
        (C.support i).owner = (C.support j).owner := by
  constructor
  · intro h
    exact D.owner_injective (D.distinct h)
  · intro h
    rw [h]

end StrictVoronoiCover.ActualAngularCycle

/-- A raw strict competitor produces an actual simple supported core with
proved angular resource at the fixed origin.  No core, winding, ownership,
face list, or abstract network is assumed at this entry point. -/
theorem reduce_strict_cover_to_supported_core {centers : Fin 21 → Point} {r R : ℝ}
    (hc : covers 21 centers r) (hr : r < R) (hR : R ≤ (upperRadius : ℝ)) :
    ∃ D : StrictVoronoiCover R, r < D.rho ∧
      ∃ C : D.ActualAngularCycle,
        (12 ≤ D.B ∧ D.B ≤ 15) ∧
        (3 ≤ C.cycle.length ∧ C.cycle.length ≤ D.I) ∧
        (1 ≤ C.K ∧ C.K ≤ C.cycle.length) ∧
        2 * Real.pi ≤ ∑ i : Fin C.cycle.length,
          signedAngle (D.center (C.cycle.vertex i))
            (D.center (C.cycle.vertex (finRotate C.cycle.length i))) := by
  obtain ⟨D, hrD⟩ := reduce_strict_cover hc hr (hR.trans_lt upperRadius_lt_half)
  obtain ⟨C⟩ := D.actual_angular_cycle_exists hR
  refine ⟨D, hrD, C, ⟨D.twelve_le_boundary hR, D.boundary_le_fifteen hR⟩,
    ⟨C.three_le_length, C.length_le_interior_sites⟩,
    ⟨C.used_count_pos, C.used_count_le_edges⟩, ?_⟩
  exact C.origin_angular_lower_explicit hR

end
end DiskCovering.N21.Lower.Classification
