module

public import DiskCovering.N27.Lower.Classification.ActualShell
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Classification.Bundle03

@[expose] public section

/-!
The original central block triangles enclose the origin.  Their complete
frontier is supported on the actual simple shell and lies strictly outside
the fixed U disk.  The original root site lies strictly inside that disk.
Every radial direction consequently meets a real shell segment.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.N27.Root (upperRadius_pos upperRadius)
open DiskCovering.Geometry.Basic (blend length length_nonneg length_sq sqNorm sqNorm_scale vadd vsmul vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def fullBlockRegion : Set Point := triangleUnion C.blockFaces

def actualShellTrace : Set Point := DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier.edgeTrace C.centers C.blockBoundary

theorem fullBlockRegion_compact : IsCompact C.fullBlockRegion :=
  triangleUnion_isCompact C.prepared.normalizedCover C.prepared.normalized C.blockFaces

theorem actualShellTrace_compact : IsCompact C.actualShellTrace :=
  DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier.edgeTrace_isCompact C.centers C.blockBoundary

theorem fullBlockRegion_frontier_subset :
    frontier C.fullBlockRegion ⊆ C.actualShellTrace :=
  triangleUnion_frontier_subset_trace C.prepared.normalizedCover
    C.prepared.normalized C.blockFaces

theorem actualShellTrace_far {p : Point} (hp : p ∈ C.actualShellTrace) :
    upperRadius < length p := by
  obtain ⟨e,he,t,ht,ht1,rfl⟩ := hp
  exact C.blockBoundary_edge_far he ht ht1

theorem actualShellTrace_exact {p : Point} : p ∈ C.actualShellTrace ↔
    ∃ i : Fin C.boundaryCycleOfBlock.length, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p = blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i))) := by
  change (∃ e ∈ C.blockBoundary, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    p = blend t (C.centers e.1) (C.centers e.2)) ↔ _
  constructor
  · rintro ⟨e,he,t,ht,ht1,hp⟩
    rw [C.blockBoundary_eq_cycle_edges] at he
    obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp he
    exact ⟨i,t,ht,ht1,hp⟩
  · rintro ⟨i,t,ht,ht1,hp⟩
    exact ⟨_,C.boundaryCycleOfBlock.edge_mem i,t,ht,ht1,hp⟩

theorem originLabel_center_mem_fullBlockRegion :
    C.centers C.originLabel ∈ C.fullBlockRegion := by
  rw [fullBlockRegion,triangleUnion_eq_common]
  exact C.originLabel_center_mem_closedBlockRegion

theorem originLabel_center_interior_fullBlockRegion :
    C.centers C.originLabel ∈ interior C.fullBlockRegion := by
  by_contra hn
  have hfront : C.centers C.originLabel ∈ frontier C.fullBlockRegion :=
    ⟨by rw [C.fullBlockRegion_compact.isClosed.closure_eq]
        exact C.originLabel_center_mem_fullBlockRegion,hn⟩
  have hfar := C.actualShellTrace_far (C.fullBlockRegion_frontier_subset hfront)
  exact not_lt_of_ge (C.fullBlock_origin_center_near.trans C.below_upper.le) hfar

/-- An actual open disk around the origin is contained in the union of
all original block triangles.  The proof needs no convexity of that union. -/
theorem upperDisk_subset_fullBlockRegion :
    {p : Point | sqNorm p < upperRadius^2} ⊆ C.fullBlockRegion := by
  apply DiskCovering.Geometry.Basic.PlaneTriangleTopology.disk_subset_of_frontier_barrier C.centers C.fullBlockRegion_compact.isClosed
  · refine ⟨C.centers C.originLabel,C.originLabel_center_interior_fullBlockRegion,?_⟩
    have hlen := C.fullBlock_origin_center_near.trans_lt C.below_upper
    have hn := length_nonneg (C.centers C.originLabel)
    change sqNorm (C.centers C.originLabel) < upperRadius ^ 2
    rw [← length_sq]
    nlinarith [upperRadius_pos]
  · intro p hp _hn
    have hfar := C.actualShellTrace_far (C.fullBlockRegion_frontier_subset hp)
    have hn := length_nonneg p
    rw [← length_sq]
    nlinarith [upperRadius_pos]

theorem origin_interior_fullBlockRegion : (0,0) ∈ interior C.fullBlockRegion := by
  apply mem_interior_iff_mem_nhds.mpr
  have hD : IsOpen {p : Point | sqNorm p < upperRadius^2} :=
    isOpen_lt (by fun_prop [sqNorm]) continuous_const
  have hzero : (0,0) ∈ {p : Point | sqNorm p < upperRadius^2} := by
    simp only [Set.mem_ofPred_eq,sqNorm,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact pow_pos upperRadius_pos 2
  exact Filter.mem_of_superset (hD.mem_nhds hzero) C.upperDisk_subset_fullBlockRegion

/-- Every unit direction meets a genuine segment of the complete simple
shell.  Both endpoint labels and the positive radial multiplier are actual
objects belonging to the original prepared competitor. -/
theorem fullShell_ray_hit (u : Point) (hu : sqNorm u = 1) :
    ∃ i : Fin C.boundaryCycleOfBlock.length, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∃ s : ℝ, 0 < s ∧
        blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length i))) = vsmul s u := by
  let x : Point := vsmul (upperRadius/2) u
  have hxnorm : sqNorm x = (upperRadius/2)^2 := by
    dsimp [x]
    rw [sqNorm_scale,hu,mul_one]
  have hx : x ∈ C.fullBlockRegion := C.upperDisk_subset_fullBlockRegion (by
    change sqNorm x < upperRadius ^ 2
    rw [hxnorm]
    nlinarith [upperRadius_pos])
  have hxne : x ≠ (0,0) := by
    intro he
    have hz : sqNorm x = 0 := by simp [he,sqNorm]
    rw [hxnorm] at hz
    nlinarith [upperRadius_pos]
  obtain ⟨a,ha,hfront⟩ := DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray_frontier C.fullBlockRegion_compact
    (0,0) x hx hxne
  have htrace := C.fullBlockRegion_frontier_subset hfront
  obtain ⟨i,t,ht,ht1,hseg⟩ := C.actualShellTrace_exact.mp htrace
  refine ⟨i,t,ht,ht1,a*(upperRadius/2),mul_pos (by linarith) (by linarith [upperRadius_pos]),?_⟩
  rw [← hseg]
  apply Prod.ext <;> dsimp [DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray,x,vadd,vsmul,vsub] <;> ring




end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
