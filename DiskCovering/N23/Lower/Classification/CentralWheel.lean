module

public import DiskCovering.N23.Lower.Classification.AnnulusFaces
public import DiskCovering.N23.Lower.Classification.Incidence

@[expose] public section

/-! For a single topological deep site, its actual degree is between four
and the rim size.  Equality forces every central face to be a wheel face,
using the proved no-separating-triangle theorem and the actual rim's
one-face incidence. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def rootNeighbors : Finset (Fin D.m) := neighbors D.center D.centralRoot.val
def rootDegree : ℕ := D.rootNeighbors.card

theorem root_degree_four : 4 ≤ D.rootDegree :=
  interior_degree_at_least_four D.normalizedCover D.prepared.private_points
    D.centralRoot.val (mem_interiorSites.mp D.centralRoot.property)

theorem rootNeighbors_centralShell (hz : D.centralDeep.card = 1) :
    D.rootNeighbors ⊆ D.centralShell := by
  intro a ha
  have hadj := mem_neighbors.mp ha
  have hQ := block_deep_neighbors D.centralRoot (deep_bypass D.normalizedCover)
    (origin_mem D.centralRoot) D.centralRoot_not_shell hadj
  refine Finset.mem_inter.mpr ⟨hQ, ?_⟩
  by_contra hs
  have hd : a ∈ D.centralDeep := Finset.mem_sdiff.mpr ⟨hQ, hs⟩
  rw [D.unique_deep hz] at hd
  exact hadj.1 (Finset.mem_singleton.mp hd).symm

theorem root_degree_le_shell (hz : D.centralDeep.card = 1) :
    D.rootDegree ≤ D.centralShell.card :=
  Finset.card_le_card (D.rootNeighbors_centralShell hz)

theorem rootNeighbors_eq_shell (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) : D.rootNeighbors = D.centralShell :=
  Finset.eq_of_subset_of_card_le (D.rootNeighbors_centralShell hz) hm.ge

theorem wheel_root_adjacent (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) (i : Fin D.centralBoundary.size) :
    VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex i) := by
  apply mem_neighbors.mp
  change D.centralBoundary.vertex i ∈ D.rootNeighbors
  rw [D.rootNeighbors_eq_shell hz hm]
  exact D.centralBoundary.vertex_mem i

theorem centralRim_adjacent (i : Fin D.centralBoundary.size) :
    VoronoiAdjacent D.center (D.centralBoundary.vertex i)
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)) := by
  let f := D.centralBoundary.insideFace i
  obtain ⟨_, _, ha, hb, hab, _⟩ :=
    directed_edge_owners D.normalizedCover f (D.centralBoundary.inside_edge i)
  exact ⟨hab, D.witness f, D.witness_nearest f ha, D.witness_nearest f hb⟩

theorem centralRoot_ne_rim (i : Fin D.centralBoundary.size) :
    D.centralRoot.val ≠ D.centralBoundary.vertex i := by
  intro h
  exact D.centralRoot_not_shell (h.symm ▸ (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2)

theorem centralRim_face_unique (i : Fin D.centralBoundary.size) (f : D.Face)
    (hQ : f.val ⊆ D.centralBlock)
    (ha : D.centralBoundary.vertex i ∈ f.val)
    (hb : D.centralBoundary.vertex (finRotate D.centralBoundary.size i) ∈ f.val) :
    f = D.centralBoundary.insideFace i := by
  have hc := DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card_one_of_rim D.normalizedCover
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem D.centralBoundary i)
  apply Finset.card_le_one.mp hc.le f
    (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr ⟨hQ, ha, hb⟩)
    (D.centralBoundary.insideFace i)
  obtain ⟨_, _, hia, hib, _⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mpr
    ⟨D.centralBoundary.inside_subset i, hia, hib⟩

/-- This identifies the original inside face, not a replacement triangle
chosen from a new triangulation. -/
theorem wheel_insideFace_vertices (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) (i : Fin D.centralBoundary.size) :
    (D.centralBoundary.insideFace i).val =
      {D.centralRoot.val, D.centralBoundary.vertex i,
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i)} := by
  have ha := D.wheel_root_adjacent hz hm i
  have hb := D.centralRim_adjacent i
  have hc := voronoiDualGraph_symmetric D.center
    (D.wheel_root_adjacent hz hm (finRotate D.centralBoundary.size i))
  obtain ⟨f, hf⟩ := D.three_cycle_is_face ha hb hc
  have hQ : f.val ⊆ D.centralBlock := by
    rw [hf]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact origin_mem D.centralRoot
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
    · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
  have he := D.centralRim_face_unique i f hQ (by rw [hf]; simp) (by rw [hf]; simp)
  rwa [he] at hf

theorem wheel_insideFace_rim_members (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) (i j : Fin D.centralBoundary.size) :
    D.centralBoundary.vertex j ∈ (D.centralBoundary.insideFace i).val ↔
      j = i ∨ j = finRotate D.centralBoundary.size i := by
  rw [D.wheel_insideFace_vertices hz hm]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (he | he | he)
    · exact (D.centralRoot_ne_rim j he.symm).elim
    · exact Or.inl (D.centralBoundary.vertex.injective he)
    · exact Or.inr (D.centralBoundary.vertex.injective he)
  · rintro (rfl | rfl) <;> simp

theorem wheel_insideFace_injective (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) :
    Function.Injective D.centralBoundary.insideFace := by
  intro i j hij
  have hi : i = j ∨ i = finRotate D.centralBoundary.size j := by
    apply (D.wheel_insideFace_rim_members hz hm j i).mp
    rw [← hij, D.wheel_insideFace_vertices hz hm]
    simp
  have hn : finRotate D.centralBoundary.size i = j ∨
      finRotate D.centralBoundary.size i = finRotate D.centralBoundary.size j := by
    apply (D.wheel_insideFace_rim_members hz hm j (finRotate D.centralBoundary.size i)).mp
    rw [← hij, D.wheel_insideFace_vertices hz hm]
    simp
  rcases hi with he | he
  · exact he
  rcases hn with hn | hn
  · have hf := D.centralBoundary.inside_edge i
    have hp : (D.centralBoundary.vertex i,
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i)) =
        (D.centralBoundary.vertex (finRotate D.centralBoundary.size j),
          D.centralBoundary.vertex j) :=
      Prod.ext (congrArg D.centralBoundary.vertex he)
        (congrArg D.centralBoundary.vertex hn)
    rw [hij, hp] at hf
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover _
      (D.centralBoundary.inside_edge j) hf).elim
  · exact (finRotate D.centralBoundary.size).injective hn

theorem single_deep_face_count (hz : D.centralDeep.card = 1) :
    D.centralFaces.card = D.centralBoundary.size := by
  have h := D.central_face_count'
  have hQ := D.centralBlock_card
  have hS := D.centralBoundary_size
  omega

theorem wheel_insideFace_image (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) :
    Finset.univ.image D.centralBoundary.insideFace = D.centralFaces := by
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact (D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset i)
  · rw [Finset.card_image_of_injective _ (D.wheel_insideFace_injective hz hm),
      Finset.card_univ, Fintype.card_fin, D.single_deep_face_count hz]

theorem wheel_faces_complete (hz : D.centralDeep.card = 1)
    (hm : D.rootDegree = D.centralShell.card) (f : D.Face) (hf : f ∈ D.centralFaces) :
    ∃ i : Fin D.centralBoundary.size,
      f.val = {D.centralRoot.val, D.centralBoundary.vertex i,
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i)} := by
  rw [← D.wheel_insideFace_image hz hm] at hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
  exact ⟨i, D.wheel_insideFace_vertices hz hm i⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
