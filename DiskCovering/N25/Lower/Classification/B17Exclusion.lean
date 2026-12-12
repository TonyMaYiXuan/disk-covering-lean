module

public import DiskCovering.N25.Lower.Classification.B17Projection
public import DiskCovering.N25.Lower.Classification.B17WheelTransport

@[expose] public section

/-!
With seven actual shell sites and only one deep site there is no all-shell
face. Every actual inside rim face therefore contains the unique deep site;
these incidences form the seven-spoke wheel excluded by the common capacity
theorem. The result implies the B17 exclusion and tightens the other cases.
-/

namespace DiskCovering.N25.Lower.Classification.B17Exclusion
open Root (radius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section

theorem deep_singleton_of_one {ρ : ℝ} (C : Prepared25 ρ)
    (hD : (deepSites C.center).card = 1) :
    deepSites C.center = {C.originSite.val} := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hD
  have hm := C.originSite_deep
  rw [hz,Finset.mem_singleton] at hm
  simpa only [←hm] using hz

theorem central_eq_interior_of_seven_one {ρ : ℝ} (C : Prepared25 ρ)
    (hS : (shellSites C.center).card = 7) (hD : (deepSites C.center).card = 1) :
    C.centralBlock = interiorSites C.center := by
  have hsplit := shell_card_add_deep_card C.center
  have hi : (interiorSites C.center).card = 8 := by omega
  apply Finset.eq_of_subset_of_card_le C.centralCutData.interior
  rw [hi]
  exact C.central_block_eight

theorem central_shell_eq_of_seven_one {ρ : ℝ} (C : Prepared25 ρ)
    (hS : (shellSites C.center).card = 7) (hD : (deepSites C.center).card = 1) :
    C.centralShell = shellSites C.center := by
  change C.centralBlock ∩ shellSites C.center = shellSites C.center
  rw [central_eq_interior_of_seven_one C hS hD]
  exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)

theorem wheel_conditions_of_seven_one {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock)
    (hS : (shellSites C.center).card = 7) (hD : (deepSites C.center).card = 1) :
    DiskCovering.N25.Lower.Classification.B17WheelTransport.WheelConditions C D where
  size_seven := by
    have h := D.size_eq_shell_card
    change D.size = C.centralShell.card at h
    rw [central_shell_eq_of_seven_one C hS hD,hS] at h
    exact h
  origin_neighbors_shell := by
    intro j hj
    have hi := DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior C.originSite.property
      (Finset.mem_sdiff.mp C.originSite_deep).2 hj
    have hs : j ∈ shellSites C.center := by
      by_contra hn
      have hd : j ∈ deepSites C.center := Finset.mem_sdiff.mpr ⟨hi,hn⟩
      rw [deep_singleton_of_one C hD,Finset.mem_singleton] at hd
      exact hj.1 hd.symm
    rw [central_shell_eq_of_seven_one C hS hD]
    exact hs

theorem origin_mem_inside_face {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock)
    (hS : (shellSites C.center).card = 7) (hD : (deepSites C.center).card = 1)
    (i : Fin D.size) : C.originSite.val ∈ (D.insideFace i).val := by
  by_contra hn
  have hsubset : (D.insideFace i).val ⊆ shellSites C.center := by
    intro j hj
    by_contra hnot
    have hblock : j∈C.centralBlock := D.inside_subset i hj
    have hinterior : j∈interiorSites C.center := C.centralCutData.interior hblock
    have hdeep : j∈deepSites C.center := Finset.mem_sdiff.mpr ⟨hinterior,hnot⟩
    rw [deep_singleton_of_one C hD,Finset.mem_singleton] at hdeep
    subst j
    exact hn hj
  exact DiskCovering.N25.Lower.Classification.B17Projection.no_shell_face_of_seven_shell C hS (D.insideFace i) hsubset

theorem actual_all_spokes {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock)
    (hS : (shellSites C.center).card = 7) (hD : (deepSites C.center).card = 1)
    (i : Fin D.size) : VoronoiAdjacent C.center C.originSite.val (D.vertex i) := by
  obtain ⟨_,_,hleft,_,_,_⟩ := directed_edge_owners C.normalizedCover
    (D.insideFace i) (D.inside_edge i)
  exact ⟨DiskCovering.N25.Lower.Classification.B17WheelTransport.hub_ne_vertex C D i,(D.insideFace i).witness,
    (D.insideFace i).witness_mem C.normalizedCover.no_three_collinear _
      (origin_mem_inside_face C D hS hD i),
    (D.insideFace i).witness_mem C.normalizedCover.no_three_collinear _ hleft⟩

/-- Seven actual shell sites force at least two actual deep sites. -/
theorem seven_shell_deep_at_least_two {ρ : ℝ} (C : Prepared25 ρ)
    (hS : (shellSites C.center).card = 7) : 2 ≤ (deepSites C.center).card := by
  by_contra hn
  have hdpos := Finset.card_pos.mpr C.deep_nonempty
  have hD : (deepSites C.center).card = 1 := by omega
  exact DiskCovering.N25.Lower.Classification.B17WheelTransport.exclude_full_hub C C.centralBoundary
    (wheel_conditions_of_seven_one C C.centralBoundary hS hD)
    (actual_all_spokes C C.centralBoundary hS hD)

/-- Every actual prepared strict 25-cover has at least nine interior sites. -/
theorem interior_at_least_nine {ρ : ℝ} (C : Prepared25 ρ) :
    9 ≤ (interiorSites C.center).card := by
  by_contra hn
  have hsplit := shell_card_add_deep_card C.center
  have hs := C.shell_seven
  have hd := Finset.card_pos.mpr C.deep_nonempty
  have hs7 : (shellSites C.center).card = 7 := by omega
  have hd2 := seven_shell_deep_at_least_two C hs7
  omega

/-- No actual prepared strict 25-cover has 17 boundary sites. -/
theorem boundary_ne_seventeen {ρ : ℝ} (C : Prepared25 ρ) :
    C.boundary.count ≠ 17 := by
  intro hB
  have hi := interior_at_least_nine C
  have hsum := boundary_card_add_interior_card C.center
  have hboundary := C.boundary.count_eq_boundary_card
  have hbudget := C.within_budget
  omega

theorem boundary_parent {ρ : ℝ} (C : Prepared25 ρ) :
    C.boundary.count=14 ∨ C.boundary.count=15 ∨ C.boundary.count=16 := by
  have hlo := C.boundary_lower
  have hhi := C.boundary_upper
  have hne := boundary_ne_seventeen C
  omega

/-- An arbitrary strictly better cover reduces to one of the three
remaining actual boundary domains, keeping the prepared cover itself. -/
theorem strict_cover_to_remaining_parents {c : Fin 25 → Point} {r : ℝ}
    (hc : covers 25 c r) (hr : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ ∃ C : Prepared25 ρ,
      C.boundary.count=14 ∨ C.boundary.count=15 ∨ C.boundary.count=16 := by
  obtain ⟨ρ,hrρ,⟨C⟩⟩ := prepare25 hc hr
  exact ⟨ρ,hrρ,C,boundary_parent C⟩


end
end DiskCovering.N25.Lower.Classification.B17Exclusion
