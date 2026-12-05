module

public import DiskCovering.N27.Lower.Classification.CentralBoundary
public import DiskCovering.N27.Lower.Classification.AdjacentDeepStars

@[expose] public section

/-! Number the physical central block by the original shell cycle followed
by its actual deep labels. A deep site's degree in this enumeration counts
all of its original neighbors. -/
namespace DiskCovering.N27.Classification.CentralBlockLabels

open CentralPatchBoundary CentralBarrier TwoLayerBoundaryCount
open UnitDiskVoronoi InteriorVoronoiDegree
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def deep (i : Fin C.blockDeep.card) : Fin C.siteCount := (C.blockDeep.equivFin.symm i).val

theorem deep_mem (i : Fin C.blockDeep.card) : deep C i ∈ C.blockDeep :=
  (C.blockDeep.equivFin.symm i).property

theorem deep_injective : Function.Injective (deep C) :=
  fun _ _ he => C.blockDeep.equivFin.symm.injective (Subtype.ext he)

theorem deep_is_deep (i : Fin C.blockDeep.card) : deep C i ∈ deepSites C.centers := by
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp (deep_mem C i)
  exact Finset.mem_sdiff.mpr ⟨C.block_subset_nonowners hi, hn⟩

variable (D : Data C.centers C.block)

def site : Fin (D.size + C.blockDeep.card) → Fin C.siteCount :=
  Fin.addCases D.vertex (deep C)

@[simp] theorem site_shell (i : Fin D.size) :
    site C D (i.castAdd C.blockDeep.card) = D.vertex i := by
  simp only [site, Fin.addCases_left]

@[simp] theorem site_deep (i : Fin C.blockDeep.card) :
    site C D (Fin.natAdd D.size i) = deep C i := by
  simp only [site, Fin.addCases_right]

theorem site_mem (i : Fin (D.size + C.blockDeep.card)) : site C D i ∈ C.block := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [site_shell]
    exact (Finset.mem_inter.mp (D.vertex_mem j)).1
  · intro j
    rw [site_deep]
    exact (Finset.mem_sdiff.mp (deep_mem C j)).1

theorem site_injective : Function.Injective (site C D) := by
  have hdisjoint (i : Fin D.size) (j : Fin C.blockDeep.card) : D.vertex i ≠ deep C j := by
    intro he
    exact (Finset.mem_sdiff.mp (deep_mem C j)).2 (he ▸ (Finset.mem_inter.mp (D.vertex_mem i)).2)
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      simp only [site_shell] at he
      exact congrArg (Fin.castAdd C.blockDeep.card) (D.vertex.injective he)
    · intro j he
      exact (hdisjoint i j (by simpa only [site_shell, site_deep] using he)).elim
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      exact (hdisjoint j i (by simpa only [site_shell, site_deep] using he.symm)).elim
    · intro j he
      simp only [site_deep] at he
      exact congrArg (Fin.natAdd D.size) (deep_injective C he)

theorem exists_site {j : Fin C.siteCount} (hj : j ∈ C.block) : ∃ i, site C D i = j := by
  classical
  by_cases hs : j ∈ shellSites C.centers
  · have hm := Finset.mem_inter.mpr ⟨hj, hs⟩
    rw [← D.vertex_image] at hm
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
    exact ⟨i.castAdd C.blockDeep.card, (site_shell C D i).trans he⟩
  · let j' : {i // i ∈ C.blockDeep} := ⟨j, Finset.mem_sdiff.mpr ⟨hj, hs⟩⟩
    refine ⟨Fin.natAdd D.size (C.blockDeep.equivFin j'), ?_⟩
    simp [site_deep, deep, j']

def blockNeighbors (i : Fin (D.size + C.blockDeep.card)) :
    Finset (Fin (D.size + C.blockDeep.card)) := by
  classical
  exact Finset.univ.filter (fun j => VoronoiAdjacent C.centers (site C D i) (site C D j))

theorem mem_blockNeighbors {i j : Fin (D.size + C.blockDeep.card)} :
    j ∈ blockNeighbors C D i ↔ VoronoiAdjacent C.centers (site C D i) (site C D j) := by
  classical
  simp [blockNeighbors]

theorem deep_neighbors_image (i : Fin C.blockDeep.card) :
    (blockNeighbors C D (Fin.natAdd D.size i)).image (site C D) =
      neighbors C.centers (deep C i) := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact mem_neighbors.mpr (by simpa only [site_deep] using (mem_blockNeighbors C D).mp hk)
  · intro hj
    have h := mem_neighbors.mp hj
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp (deep_mem C i)
    have hjB := C.cutData.deep_neighbors (deep C i) hi hn j h
    obtain ⟨k, hk⟩ := exists_site C D hjB
    exact Finset.mem_image.mpr ⟨k, (mem_blockNeighbors C D).mpr (by rwa [site_deep, hk]), hk⟩

theorem deep_degree (i : Fin C.blockDeep.card) :
    (blockNeighbors C D (Fin.natAdd D.size i)).card = (neighbors C.centers (deep C i)).card := by
  classical
  rw [← deep_neighbors_image C D i, Finset.card_image_of_injective _ (site_injective C D)]

theorem deep_degree_ge_four (i : Fin C.blockDeep.card) :
    4 ≤ (blockNeighbors C D (Fin.natAdd D.size i)).card := by
  rw [deep_degree]
  exact interior_degree_at_least_four C.prepared.normalizedCover C.prepared.private_points _
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (deep_is_deep C i)).1)

/-- The four-four obstruction applies directly to the exact degrees of
the actual central graph, independently of the choice of deep numbering. -/
theorem no_adjacent_deep_four_four {i j : Fin C.blockDeep.card}
    (hij : Fin.natAdd D.size j ∈ blockNeighbors C D (Fin.natAdd D.size i))
    (hi : (blockNeighbors C D (Fin.natAdd D.size i)).card = 4)
    (hj : (blockNeighbors C D (Fin.natAdd D.size j)).card = 4) : False := by
  rw [deep_degree] at hi hj
  exact C.no_adjacent_deep_degree_four (deep_is_deep C i) (deep_is_deep C j)
    (by simpa only [site_deep] using (mem_blockNeighbors C D).mp hij) hi hj

end
end DiskCovering.N27.Classification.CentralBlockLabels
