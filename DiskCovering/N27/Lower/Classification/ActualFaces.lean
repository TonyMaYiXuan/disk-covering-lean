module

public import DiskCovering.N27.Lower.Classification.ActualCompetitor
public import DiskCovering.N27.Lower.Classification.Parents
public import DiskCovering.N27.Lower.Classification.DeepContainment

@[expose] public section

/-!
# Original-label face transport for the central block

Two actual neighbors in the block force any nonowner into the block.  Hence
an actual face across two block vertices has an owner as its third vertex
whenever that vertex is outside the block.  The same face witness gives the
three rods and the whole straight-edge barrier.  No proposed mesh or extra
empty-circle hypothesis is supplied.

Constructing a simple oriented shell whose consecutive edges have these
outside faces remains a separate geometric task.
-/

namespace DiskCovering.N27.Classification
namespace ActualCompetitor

open UnitDiskVoronoi CentralBarrier TwoLayerBoundaryCount CentralRootBlock

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem root_noncut : RootBlock.NonCut (adj C.centers) C.root := by
  apply CentralRootBlock.deep_bypass C.prepared.normalizedCover C.root
  exact (Finset.mem_sdiff.mp C.originLabel_deep).2

/-- Deleting any one original nonowner leaves any two surviving block
vertices connected in the original nonowner graph.  The statement names
that ambient graph explicitly; an induced simple-shell realization is not
being silently supplied by it. -/
theorem block_pair_avoids (i j s : InteriorVertex C.centers)
    (hi : i.val ∈ C.block) (hj : j.val ∈ C.block)
    (hsi : s ≠ i) (hsj : s ≠ j) :
    RootBlock.Avoid (adj C.centers) s i j := by
  have hi' := (RootBlock.mem_block (adj C.centers)).mp ((mem_originalBlock C.root i).mp hi)
  have hj' := (RootBlock.mem_block (adj C.centers)).mp ((mem_originalBlock C.root j).mp hj)
  by_cases hs : s = C.root
  · subst s
    exact C.root_noncut i j hsi.symm hsj.symm
      ((RootBlock.reachable_symm (adj C.centers) (adj_symm C.centers) hi'.1).trans hj'.1)
  · exact ((hi'.2 s hs hsi).symm (adj C.centers) (adj_symm C.centers)).trans
      (adj C.centers) (hj'.2 s hs hsj)

theorem block_closed_under_two_neighbors {i j k : Fin C.siteCount}
    (hi : i ∈ C.block) (hj : j ∈ C.block) (hij : i ≠ j)
    (hk : k ∈ C.nonowners)
    (hki : VoronoiAdjacent C.centers k i) (hkj : VoronoiAdjacent C.centers k j) :
    k ∈ C.block := by
  classical
  let vi : InteriorVertex C.centers := ⟨i, C.block_subset_nonowners hi⟩
  let vj : InteriorVertex C.centers := ⟨j, C.block_subset_nonowners hj⟩
  let vk : InteriorVertex C.centers := ⟨k, hk⟩
  have hvi : vi ∈ RootBlock.block (adj C.centers) C.root :=
    (mem_originalBlock C.root vi).mp hi
  have hvj : vj ∈ RootBlock.block (adj C.centers) C.root :=
    (mem_originalBlock C.root vj).mp hj
  have hvij : vi ≠ vj := fun he => hij (congrArg Subtype.val he)
  exact (mem_originalBlock C.root vk).mpr
    (RootBlock.mem_of_two_neighbors (adj C.centers) (adj_symm C.centers)
      hvi hvj hvij hki hkj)

theorem outside_neighbor_unique {i j k : Fin C.siteCount}
    (hi : i ∈ C.block) (hj : j ∈ C.block)
    (hk : k ∈ C.nonowners) (hkout : k ∉ C.block)
    (hki : VoronoiAdjacent C.centers k i) (hkj : VoronoiAdjacent C.centers k j) :
    i = j := by
  by_contra hij
  exact hkout (C.block_closed_under_two_neighbors hi hj hij hk hki hkj)

theorem face_adjacency (f : C.Face) {i j : Fin C.siteCount}
    (hi : i ∈ f.val) (hj : j ∈ f.val) (hij : i ≠ j) :
    VoronoiAdjacent C.centers i j :=
  ⟨hij, C.faceWitness f, C.faceWitness_nearest f hi, C.faceWitness_nearest f hj⟩

/-- The external third site is a true boundary owner.  This is not the
radial condition `length center ≥ 1-U` substituted for owner membership. -/
theorem external_face_third_is_owner (f : C.Face) {i j k : Fin C.siteCount}
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hi : i ∈ C.block) (hj : j ∈ C.block) (hij : i ≠ j)
    (hkout : k ∉ C.block) : k ∈ C.owners := by
  classical
  by_contra hkowner
  have hk : k ∈ C.nonowners := mem_interiorSites.mpr hkowner
  have hki : k ≠ i := by
    intro he
    exact hkout (he.symm ▸ hi)
  have hkj : k ≠ j := by
    intro he
    exact hkout (he.symm ▸ hj)
  exact hkout (C.block_closed_under_two_neighbors hi hj hij hk
    (C.face_adjacency f hkf hif hki) (C.face_adjacency f hkf hjf hkj))

theorem faceWitness_empty (f : C.Face) {i : Fin C.siteCount} (hi : i ∈ f.val)
    (j : Fin C.siteCount) :
    sqDist (C.faceWitness f) (C.centers i) ≤ sqDist (C.faceWitness f) (C.centers j) :=
  (C.faceWitness_nearest f hi).2 j

theorem faceWitness_far_of_owner (f : C.Face) {o : Fin C.siteCount}
    (hof : o ∈ f.val) (ho : o ∈ C.owners) :
    1 - 2 * C.coveringRadius ≤ length (C.faceWitness f) := by
  have hfar := C.owner_far ho
  have hnear := length_le_radius_of_sqDist_le C.radius_nonneg (C.faceWitness_rods f hof)
  have htriangle := length_vsub_triangle (C.centers o) (C.faceWitness f) (0, 0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (C.centers o) (C.faceWitness f)] at htriangle
  linarith

theorem face_edge_far_of_owner (f : C.Face) {i j o : Fin C.siteCount}
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hof : o ∈ f.val) (ho : o ∈ C.owners)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - 3 * C.coveringRadius ≤ length (blend t (C.centers i) (C.centers j)) := by
  have hci : sqDist (C.centers i) (C.faceWitness f) ≤ C.coveringRadius ^ 2 := by
    have he : sqDist (C.centers i) (C.faceWitness f) =
        sqDist (C.faceWitness f) (C.centers i) := by unfold sqDist; ring
    rw [he]
    exact C.faceWitness_rods f hif
  have hcj : sqDist (C.centers j) (C.faceWitness f) ≤ C.coveringRadius ^ 2 := by
    have he : sqDist (C.centers j) (C.faceWitness f) =
        sqDist (C.faceWitness f) (C.centers j) := by unfold sqDist; ring
    rw [he]
    exact C.faceWitness_rods f hjf
  have hnear := length_le_radius_of_sqDist_le C.radius_nonneg
    (StarBoundaryCover.disk_blend ht0 ht1 hci hcj)
  have hfar := C.faceWitness_far_of_owner f hof ho
  have htriangle := length_vsub_triangle (C.faceWitness f)
    (blend t (C.centers i) (C.centers j)) (0, 0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (C.faceWitness f) (blend t (C.centers i) (C.centers j))] at htriangle
  linarith

theorem external_face_edge_barrier (f : C.Face) {i j k : Fin C.siteCount}
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hi : i ∈ C.block) (hj : j ∈ C.block) (hij : i ≠ j) (hkout : k ∉ C.block)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    upperRadius < length (blend t (C.centers i) (C.centers j)) := by
  have ho := C.external_face_third_is_owner f hif hjf hkf hi hj hij hkout
  have hfar := C.face_edge_far_of_owner f hif hjf hkf ho ht0 ht1
  linarith [C.below_upper, upperRadius_lt_quarter]

theorem nonowner_degree {i : Fin C.siteCount} (hi : i ∈ C.nonowners) :
    4 ≤ (InteriorVoronoiDegree.neighbors C.centers i).card :=
  InteriorVoronoiDegree.interior_degree_at_least_four C.prepared.normalizedCover
    C.prepared.private_points i (mem_interiorSites.mp hi)

theorem outsideBlock_card_le {b : ℕ} (hb : b ≤ C.owners.card) :
    C.outsideBlock.card ≤ 18 - b := by
  have hbudget := C.actual_budget
  have hparts := C.block_add_outside
  have hblock := C.block_card_ge_nine
  omega

theorem outsideBlock_is_shell_of_fifteen_le (hb : 15 ≤ C.owners.card) :
    C.outsideBlock ⊆ shellSites C.centers := by
  intro i hi
  have hiparts := Finset.mem_sdiff.mp hi
  by_contra hnot
  exact hiparts.2 (C.all_deep_in_block_of_fifteen_le hb
    (Finset.mem_sdiff.mpr ⟨hiparts.1, hnot⟩))

end
end ActualCompetitor




end DiskCovering.N27.Classification
