module

public import DiskCovering.N23.Lower.Classification.SupportMultiplicity
public import DiskCovering.N23.Lower.Classification.CentralCount

@[expose] public section

namespace DiskCovering.N23.Lower.Classification
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

/-- Every cycle vertex really is adjacent to its outside support owner.
Thus a deep site cannot be counted as an extra shell vertex. -/
theorem vertex_is_shell (i : Fin C.cycle.length) :
    C.cycle.vertex i ∈ shellSites D.center := by
  classical
  have hi : C.cycle.vertex i ∉ unitBoundaryCells D.center :=
    C.vertex_is_interior i
  let o := D.boundary.owner (C.support i).owner
  have ho : o ∈ unitBoundaryCells D.center :=
    (D.owner_iff o).mpr ⟨(C.support i).owner, rfl⟩
  have hio : C.cycle.vertex i ≠ o := by
    intro h
    exact hi (h.symm ▸ ho)
  have hiv : C.cycle.vertex i ∈ (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp
  have hov : o ∈ (C.support i).outside.val := by
    rw [(C.support i).outside_eq]
    simp [o]
  exact Finset.mem_filter.mpr
    ⟨mem_interiorSites.mpr hi, o, ho, hio, D.witness (C.support i).outside,
      D.witness_nearest _ hiv, D.witness_nearest _ hov⟩

theorem length_le_shell : C.cycle.length ≤ (shellSites D.center).card := by
  classical
  have hsub : Finset.univ.image C.cycle.vertex ⊆ shellSites D.center := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact C.vertex_is_shell i
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ C.cycle.vertex_injective] at h
  simpa using h

theorem length_add_one_le_interior : C.cycle.length + 1 ≤ D.I := by
  have hsum := shell_card_add_deep_card D.center
  have hdeep : 1 ≤ (deepSites D.center).card := by
    rw [← D.centralDeep_eq]
    exact D.one_le_centralDeep
  have hlen := C.length_le_shell
  rw [D.interior_card_eq] at hsum
  omega

theorem length_le_nine : C.cycle.length ≤ 9 := by
  have h := C.length_add_one_le_interior
  have hI := D.interior_count_range
  omega

theorem length_add_boundary_le_twenty_two : C.cycle.length + D.B ≤ 22 := by
  have h := C.length_add_one_le_interior
  have hs := D.boundary_add_interior
  have hm := D.within_budget
  omega

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N23.Lower.Classification
