module

public import DiskCovering.N27.Lower.Classification.DeepContainment
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink

@[expose] public section

/-!
The actual unique-deep star, before any canonical support word is chosen.
All statements below start with the original ActualCompetitor and use its
original labels, original adjacencies, and original incident Voronoi faces.
They do not assume a shell ordering theorem or a finite catalog hit.

-/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier
open InteriorVoronoiDegree VoronoiInteriorLink CentralPatchBoundary
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem oneDeep_blockDeep_eq_singleton (hd : C.blockDeep.card = 1) :
    C.blockDeep = {C.originLabel} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
  have ho := C.originLabel_mem_blockDeep
  rw [hx, Finset.mem_singleton] at ho
  simpa only [ho] using hx

theorem noOutside_nonowner_mem_block (ha : C.outsideBlock.card = 0)
    {j : Fin C.siteCount} (hj : j ∈ C.nonowners) : j ∈ C.block := by
  by_contra hnot
  have hmem : j ∈ C.outsideBlock := Finset.mem_sdiff.mpr ⟨hj, hnot⟩
  rw [Finset.card_eq_zero.mp ha] at hmem
  simp at hmem

/-- The cut property keeps every actual neighbor in the central block.
With just one deep site, every neighbor is a shell site. -/
theorem oneDeep_neighbor_mem_interface (hd : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : VoronoiAdjacent C.centers C.originLabel j) :
    j ∈ C.interfaceShell := by
  have hn := (Finset.mem_sdiff.mp C.originLabel_deep).2
  have hb := C.cutData.deep_neighbors _ C.originLabel_mem_block hn j hj
  have hs : j ∈ shellSites C.centers := by
    by_contra hnot
    have hdeep : j ∈ C.blockDeep := Finset.mem_sdiff.mpr ⟨hb, hnot⟩
    rw [C.oneDeep_blockDeep_eq_singleton hd, Finset.mem_singleton] at hdeep
    exact hj.1 hdeep.symm
  exact Finset.mem_inter.mpr ⟨hb, hs⟩

theorem oneDeep_actual_neighbor_count :
    4 ≤ (InteriorVoronoiDegree.neighbors C.centers C.originLabel).card := by
  apply InteriorVoronoiDegree.interior_degree_at_least_four
    C.prepared.normalizedCover C.prepared.private_points
  exact mem_interiorSites.mp (Finset.mem_sdiff.mp C.originLabel_deep).1

/-- The parent equalities account for every physical center. In particular,
there is no undisclosed center that can lie inside a purported empty sector. -/
theorem oneDeep_siteCount {B k : ℕ} (hB : C.owners.card = B)
    (hk : C.interfaceShell.card = k) (hd : C.blockDeep.card = 1)
    (ha : C.outsideBlock.card = 0) : C.siteCount = B + k + 1 := by
  have hp := C.interfaceShell_add_deep
  have ho := C.block_add_outside
  have hall : C.owners.card + C.nonowners.card = C.siteCount :=
    boundary_card_add_interior_card C.centers
  omega

/-- Reindex the genuine deep neighbors by an already constructed complete
central boundary. No assertion about their cyclic order is made here. -/
def oneDeep_neighborIndices (D : Data C.centers C.block) : Finset (Fin D.size) :=
  Finset.univ.filter (fun j => VoronoiAdjacent C.centers C.originLabel (D.vertex j))

theorem oneDeep_neighborIndices_image (D : Data C.centers C.block)
    (hd : C.blockDeep.card = 1) :
    (C.oneDeep_neighborIndices D).image D.vertex =
      InteriorVoronoiDegree.neighbors C.centers C.originLabel := by
  ext j
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact InteriorVoronoiDegree.mem_neighbors.mpr (Finset.mem_filter.mp hi).2
  · intro hj
    have hadj := InteriorVoronoiDegree.mem_neighbors.mp hj
    have hshell := C.oneDeep_neighbor_mem_interface hd hadj
    change j ∈ C.block ∩ shellSites C.centers at hshell
    rw [← D.vertex_image] at hshell
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hshell
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    simpa only [hi] using hadj

theorem oneDeep_neighborIndices_card (D : Data C.centers C.block)
    (hd : C.blockDeep.card = 1) :
    4 ≤ (C.oneDeep_neighborIndices D).card := by
  have h := C.oneDeep_actual_neighbor_count
  rw [← C.oneDeep_neighborIndices_image D hd,
    Finset.card_image_of_injective _ D.vertex.injective] at h
  exact h

/-- Every original face incident to the deep point has only actual shell
points as its other vertices. All rods still use C.faceWitness f. -/
theorem oneDeep_incident_face_vertices (hd : C.blockDeep.card = 1)
    (f : C.Face) (hroot : C.originLabel ∈ f.val) :
    f.val ⊆ insert C.originLabel C.interfaceShell := by
  intro j hj
  by_cases he : j = C.originLabel
  · subst j
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply C.oneDeep_neighbor_mem_interface hd
    exact ⟨Ne.symm he, f.witness,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hroot,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hj⟩

/-- A complete actual link, retaining all original incident faces. The
remaining geometric obligation is to identify its order with the induced
shell order and fill each intervening shell polygon, not to manufacture
new faces or new physical coordinates. -/
theorem oneDeep_exists_actual_link (hd : C.blockDeep.card = 1) :
    ∃ xs : List (Neighbor C.centers C.originLabel),
      xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧
      (∀ x ∈ xs, x.val ∈ C.interfaceShell) ∧
      (∀ x y, (activeLink C.centers C.originLabel).Adj x y ↔
        s(x,y) ∈ (FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2))) ∧
      (Finset.univ.filter (fun f : VoronoiFace C.centers => C.originLabel ∈ f.val)).image
        Subtype.val =
        ((FiniteLinkOrder.cyclePairs xs).map
          (fun ab => ({C.originLabel, ab.1.val, ab.2.val} : Finset (Fin C.siteCount)))).toFinset := by
  have hroot : C.originLabel ∉ unitBoundaryCells C.centers :=
    mem_interiorSites.mp (Finset.mem_sdiff.mp C.originLabel_deep).1
  obtain ⟨xs, hn, hl, hc, he, hf⟩ :=
    exists_ordered_internal_link C.prepared.normalizedCover hroot
  exact ⟨xs, hn, hl, hc,
    fun x _ => C.oneDeep_neighbor_mem_interface hd x.property, he, hf⟩

/-- The complete actual input for either one-deep phase parent. Only the
integer parent equalities are supplied; the original central boundary,
its complete shell indexing, and all deep neighbors are constructed. -/
theorem oneDeep_actual_boundary_star {B k : ℕ}
    (hB : C.owners.card = B) (hk : C.interfaceShell.card = k)
    (hd : C.blockDeep.card = 1) (ha : C.outsideBlock.card = 0) (hlarge : 15 ≤ B) :
    ∃ D : Data C.centers C.block,
      D.size = k ∧ C.siteCount = B + k + 1 ∧
      4 ≤ (C.oneDeep_neighborIndices D).card ∧
      (C.oneDeep_neighborIndices D).image D.vertex =
        InteriorVoronoiDegree.neighbors C.centers C.originLabel := by
  let D := C.boundary_of_fifteen_le (by omega)
  refine ⟨D, ?_, C.oneDeep_siteCount hB hk hd ha,
    C.oneDeep_neighborIndices_card D hd,
    C.oneDeep_neighborIndices_image D hd⟩
  rw [D.size_eq_shell_card]
  exact hk

end
end DiskCovering.N27.Classification.ActualCompetitor
