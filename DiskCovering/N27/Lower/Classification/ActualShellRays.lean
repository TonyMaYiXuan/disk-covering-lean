module

public import DiskCovering.N27.Lower.Classification.ActualSupportCaps
public import DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier

@[expose] public section

/-! Real rays meet the original central rim, retaining its actual face and
owner identities. The central boundary's hypotheses remain explicit. -/

namespace DiskCovering.N27.Classification.ActualCompetitor
open UnitDiskVoronoi TwoLayerBoundaryCount CentralPatchBoundary
open VoronoiFaceFrontier VoronoiFaceOrientation PlaneTriangleTopology
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def closedBlockRegion : Set Point := triangleUnion (faces C.centers C.block)

theorem closedBlockRegion_compact : IsCompact C.closedBlockRegion :=
  triangleUnion_isCompact C.prepared.normalizedCover C.prepared.normalized _

theorem closedBlockRegion_frontier_subset :
    frontier C.closedBlockRegion ⊆ edgeTrace C.centers (rim C.centers C.block) :=
  triangleUnion_frontier_subset_trace C.prepared.normalizedCover C.prepared.normalized _

theorem origin_blockFace_exists :
    ∃ f : VoronoiFace C.centers, f ∈ faces C.centers C.block ∧ C.originLabel ∈ f.val := by
  have hrootI : C.originLabel ∉ unitBoundaryCells C.centers :=
    TwoLayerBoundaryCount.mem_interiorSites.mp C.root.property
  obtain ⟨j,hj⟩ := InteriorVoronoiDegree.neighbors_nonempty
    C.prepared.private_points C.originLabel hrootI
  obtain ⟨f,hrootf,_⟩ := InteriorVoronoiDegree.neighbor_has_face
    C.prepared.normalizedCover hrootI hj
  refine ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,hrootf⟩
  intro i hi
  by_cases hir : i = C.originLabel
  · simpa only [hir] using C.originLabel_mem_block
  · apply C.cutData.deep_neighbors C.originLabel C.originLabel_mem_block
      (Finset.mem_sdiff.mp C.originLabel_deep).2 i
    exact ⟨Ne.symm hir, f.witness,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hrootf,
      f.witness_mem C.prepared.normalizedCover.no_three_collinear _ hi⟩

theorem originLabel_center_mem_closedBlockRegion :
    C.centers C.originLabel ∈ C.closedBlockRegion := by
  obtain ⟨f,hf,hroot⟩ := C.origin_blockFace_exists
  refine ⟨f,hf,?_⟩
  have hroot' : C.originLabel ∈ (positiveTriangle f).vertices := by
    rwa [positiveTriangle_vertices]
  simp only [FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hroot'
  have harea := positiveTriangle_positive C.prepared.normalizedCover f
  rcases hroot' with he | he | he <;> rw [he]
  · exact triangle_of_halfplanes harea (by simp)
      (by rw [← orient_cyclic]; exact harea.le) (by simp)
  · exact triangle_of_halfplanes harea (by simp) (by simp)
      (by rw [orient_cyclic]; exact harea.le)
  · exact triangle_of_halfplanes harea harea.le (by simp) (by simp)

theorem originLabel_center_near : length (C.centers C.originLabel) ≤ C.coveringRadius := by
  apply length_le_of_sq_le C.radius_nonneg
  have h := cell_distance_le C.prepared.cover C.originLabel_cell
  simpa [sqDist,sqNorm] using h

theorem actualShell_segment_far (D : Data C.centers C.block) (i : Fin D.size)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    upperRadius < length (blend t (C.centers (D.vertex i))
      (C.centers (D.vertex (finRotate D.size i)))) := by
  let x := blend t (C.centers (D.vertex i))
    (C.centers (D.vertex (finRotate D.size i)))
  let w := C.supportWitness D i
  have hrods := C.boundarySupport_three_rods D i
  have ha : sqDist (C.centers (D.vertex i)) w ≤ C.coveringRadius ^ 2 := by
    dsimp [w,supportWitness,sqDist] at *
    nlinarith [hrods.2.1]
  have hb : sqDist (C.centers (D.vertex (finRotate D.size i))) w ≤ C.coveringRadius ^ 2 := by
    dsimp [w,supportWitness,sqDist] at *
    nlinarith [hrods.2.2]
  have hdist := DiskRayCone.blend_in_disk ht ht1 ha hb
  have hlen := length_le_radius_of_sqDist_le C.radius_nonneg hdist
  have htri := length_vsub_triangle w x (0,0)
  rw [length_vsub_zero, length_vsub_zero] at htri
  have hw := C.supportWitness_radial_lower D i
  have howner := (C.ownerRadial_mem (C.boundarySupportOwner D i)).1
  change length (vsub x w) ≤ C.coveringRadius at hlen
  rw [length_vsub_swap w x] at htri
  change C.ownerRadial (C.boundarySupportOwner D i) - upperRadius ≤ length w at hw
  change upperRadius < length x
  linarith [upperRadius_lt_quarter, C.below_upper]

theorem upperDisk_subset_closedBlockRegion (D : Data C.centers C.block) :
    {p : Point | sqNorm p < upperRadius^2} ⊆ C.closedBlockRegion := by
  have hfar {p : Point} (hp : p ∈ frontier C.closedBlockRegion) : upperRadius < length p := by
    obtain ⟨e,he,t,ht,ht1,hp⟩ := C.closedBlockRegion_frontier_subset hp
    rw [D.rim_complete] at he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rw [hp]
    exact C.actualShell_segment_far D i ht ht1
  have hseed : C.centers C.originLabel ∈ interior C.closedBlockRegion := by
    by_contra hn
    have hf : C.centers C.originLabel ∈ frontier C.closedBlockRegion :=
      ⟨by rw [C.closedBlockRegion_compact.isClosed.closure_eq]
          exact C.originLabel_center_mem_closedBlockRegion, hn⟩
    exact not_lt_of_ge (C.originLabel_center_near.trans C.below_upper.le) (hfar hf)
  apply disk_subset_of_frontier_barrier C.centers C.closedBlockRegion_compact.isClosed
  · refine ⟨C.centers C.originLabel,hseed,?_⟩
    have hlen := C.originLabel_center_near.trans_lt C.below_upper
    have hn := length_nonneg (C.centers C.originLabel)
    change sqNorm (C.centers C.originLabel) < upperRadius^2
    rw [← length_sq]
    nlinarith [upperRadius_pos]
  · intro p hp _
    have hp' := hfar hp
    have hn := length_nonneg p
    rw [← length_sq]
    nlinarith [upperRadius_pos]

theorem actualShell_ray_hit (D : Data C.centers C.block) (u : Point) (hu : sqNorm u = 1) :
    ∃ i : Fin D.size, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ s : ℝ, 0 < s ∧
      blend t (C.centers (D.vertex i))
        (C.centers (D.vertex (finRotate D.size i))) = vsmul s u := by
  let x : Point := vsmul (upperRadius/2) u
  have hxnorm : sqNorm x = (upperRadius/2)^2 := by
    dsimp [x]
    rw [sqNorm_scale,hu,mul_one]
  have hx : x ∈ C.closedBlockRegion := C.upperDisk_subset_closedBlockRegion D (by
    change sqNorm x < upperRadius^2
    rw [hxnorm]
    nlinarith [upperRadius_pos])
  have hxne : x ≠ (0,0) := by
    intro he
    have hz : sqNorm x = 0 := by simp [he,sqNorm]
    rw [hxnorm] at hz
    nlinarith [upperRadius_pos]
  obtain ⟨a,ha,hfront⟩ := StarBoundaryCover.ray_frontier C.closedBlockRegion_compact
    (0,0) x hx hxne
  obtain ⟨e,he,t,ht,ht1,hseg⟩ := C.closedBlockRegion_frontier_subset hfront
  rw [D.rim_complete] at he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  refine ⟨i,t,ht,ht1,a*(upperRadius/2),mul_pos (by linarith) (by linarith [upperRadius_pos]),?_⟩
  rw [← hseg]
  apply Prod.ext <;> dsimp [StarBoundaryCover.ray,x,vadd,vsmul,vsub] <;> ring

end
end DiskCovering.N27.Classification.ActualCompetitor
