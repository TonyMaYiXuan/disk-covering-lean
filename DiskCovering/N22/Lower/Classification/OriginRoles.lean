module

public import DiskCovering.N22.Lower.Classification.RadialCoverage
public import DiskCovering.N22.Lower.Classification.OwnerRadius

@[expose] public section

/-!
The marked vertex is an actual nearest center at the target origin.
Its membership in the selected cycle, the exhaustion of interior labels,
and the marked restrictions on its two physical support owners are derived
from the same normalized covering.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length length_le_of_sq_le sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le closest_cell_exists)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem exists_origin_cell : ∃ i : Fin D.m, VoronoiCell D.center i (0,0) := by
  let : NeZero D.m := ⟨ne_of_gt D.positive⟩
  exact closest_cell_exists D.center (0,0) (by norm_num [inUnitDisk, sqDist])

def originSite : Fin D.m := Classical.choose D.exists_origin_cell

theorem originSite_cell : VoronoiCell D.center D.originSite (0,0) :=
  Classical.choose_spec D.exists_origin_cell

theorem originSite_sq : sqNorm (D.center D.originSite) ≤ D.rho^2 := by
  have h := cell_distance_le D.covering D.originSite_cell
  simpa [sqDist, sqNorm] using h

theorem originSite_length : length (D.center D.originSite) ≤ D.rho :=
  length_le_of_sq_le D.radius_nonneg D.originSite_sq

theorem originSite_not_owner : D.originSite ∉ D.boundaryOwners := by
  intro h
  have hfar := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering h
  linarith [D.originSite_length, D.rho_half]

theorem originSite_interior : D.originSite ∈ D.interiorSites :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, D.originSite_not_owner⟩

namespace ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def cycleVertices : Finset (Fin D.m) := Finset.univ.image C.cycle.vertex

theorem mem_cycleVertices (x : Fin D.m) :
    x ∈ C.cycleVertices ↔ ∃ i, C.cycle.vertex i=x := by simp [cycleVertices]

theorem cycleVertices_card : C.cycleVertices.card=C.cycle.length := by
  rw [cycleVertices, Finset.card_image_of_injective _ C.cycle.vertex_injective]
  simp

theorem cycleVertices_interior : C.cycleVertices ⊆ D.interiorSites := by
  intro x hx
  obtain ⟨i,rfl⟩ := (C.mem_cycleVertices x).mp hx
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C.vertex_is_interior i⟩

def OriginOnCycle : Prop := ∃ i : Fin C.cycle.length, C.cycle.vertex i=D.originSite

theorem origin_on_or_off : C.OriginOnCycle ∨ D.originSite ∉ C.cycleVertices := by
  classical
  by_cases h : D.originSite ∈ C.cycleVertices
  · exact Or.inl ((C.mem_cycleVertices _).mp h)
  · exact Or.inr h

theorem cycle_exhausts_interior (hcount : C.cycle.length=D.I) :
    C.cycleVertices=D.interiorSites := by
  apply Finset.eq_of_subset_of_card_le C.cycleVertices_interior
  rw [C.cycleVertices_card, hcount]

theorem origin_on_of_exhaustion (hcount : C.cycle.length=D.I) : C.OriginOnCycle := by
  apply (C.mem_cycleVertices _).mp
  rw [C.cycle_exhausts_interior hcount]
  exact D.originSite_interior

theorem length_lt_interior_of_origin_off (hoff : D.originSite ∉ C.cycleVertices) :
    C.cycle.length < D.I := by
  have hsub : insert D.originSite C.cycleVertices ⊆ D.interiorSites := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact D.originSite_interior
    · exact C.cycleVertices_interior hx
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hoff, C.cycleVertices_card] at hcard
  change C.cycle.length+1 ≤ D.I at hcard
  omega

/-- In the one-remaining-site branch, the marked origin center is literally
the only interior label outside the selected cycle. -/
theorem one_remaining_interior (hcount : D.I=C.cycle.length+1)
    (hoff : D.originSite ∉ C.cycleVertices) :
    D.interiorSites=insert D.originSite C.cycleVertices := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact D.originSite_interior
    · exact C.cycleVertices_interior hx
  · rw [Finset.card_insert_of_notMem hoff, C.cycleVertices_card]
    change D.I ≤ C.cycle.length+1
    omega

theorem one_remaining_label (hcount : D.I=C.cycle.length+1)
    (hoff : D.originSite ∉ C.cycleVertices) {x : Fin D.m}
    (hx : x ∈ D.interiorSites) : x=D.originSite ∨ ∃ i, C.cycle.vertex i=x := by
  rw [C.one_remaining_interior hcount hoff] at hx
  rcases Finset.mem_insert.mp hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr ((C.mem_cycleVertices x).mp hx)

def previous (i : Fin C.cycle.length) : Fin C.cycle.length :=
  (finRotate C.cycle.length).symm i

theorem next_previous (i : Fin C.cycle.length) :
    finRotate C.cycle.length (C.previous i)=i :=
  (finRotate C.cycle.length).apply_symm_apply i

def previousOwner (i : Fin C.cycle.length) : Fin D.B := (C.support (C.previous i)).owner
def nextOwner (i : Fin C.cycle.length) : Fin D.B := (C.support i).owner

theorem nextOwner_marked (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite) :
    DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i)) ≤ 3 := by
  let S := C.support i
  apply D.ownerDistance_le_three_of_origin_face S.owner S.outside D.originSite
  · rw [S.outside_eq]
    simp
  · rw [S.outside_eq]
    simp [hi]
  · exact D.originSite_sq

theorem previousOwner_marked (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite) :
    DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)) ≤ 3 := by
  let S := C.support (C.previous i)
  apply D.ownerDistance_le_three_of_origin_face S.owner S.outside D.originSite
  · rw [S.outside_eq]
    simp
  · rw [S.outside_eq]
    simp [C.next_previous, hi]
  · exact D.originSite_sq

theorem incident_owner_domains (i : Fin C.cycle.length)
    (hi : C.cycle.vertex i=D.originSite) :
    DiskCovering.N22.Lower.Residual.capacityDomain .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)) ∧
      DiskCovering.N22.Lower.Residual.capacityDomain .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i)) := by
  constructor
  · exact ⟨(D.physical_capacity_domain _).1, (D.physical_capacity_domain _).2,
      fun _ => C.previousOwner_marked i hi⟩
  · exact ⟨(D.physical_capacity_domain _).1, (D.physical_capacity_domain _).2,
      fun _ => C.nextOwner_marked i hi⟩

theorem same_owner_double_domain (i : Fin C.cycle.length)
    (hi : C.cycle.vertex i=D.originSite) :
    DiskCovering.N22.Lower.Residual.capacityDomain .markedDouble ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i)) :=
  ⟨(D.physical_capacity_domain _).1, (D.physical_capacity_domain _).2,
    fun _ => C.nextOwner_marked i hi⟩

/-- The two incident labels are physical owners, so the same/different
case split is equality of centers as well as equality of finite labels. -/
theorem same_incident_physical_owner_iff (i : Fin C.cycle.length) :
    D.center (D.boundary.owner (C.previousOwner i)) =
      D.center (D.boundary.owner (C.nextOwner i)) ↔
        C.previousOwner i=C.nextOwner i := by
  constructor
  · intro h
    exact D.owner_injective (D.distinct h)
  · intro h
    rw [h]

theorem origin_cycle_roles :
    (∃ i : Fin C.cycle.length, C.cycle.vertex i=D.originSite ∧
      DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)) ≤ 3 ∧
      DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i)) ≤ 3 ∧
      (C.previousOwner i=C.nextOwner i ∨ C.previousOwner i≠C.nextOwner i)) ∨
    (D.originSite ∉ C.cycleVertices ∧ C.cycle.length < D.I) := by
  classical
  rcases C.origin_on_or_off with ⟨i,hi⟩ | hoff
  · exact Or.inl ⟨i,hi,C.previousOwner_marked i hi,C.nextOwner_marked i hi,
      eq_or_ne _ _⟩
  · exact Or.inr ⟨hoff,C.length_lt_interior_of_origin_off hoff⟩

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
