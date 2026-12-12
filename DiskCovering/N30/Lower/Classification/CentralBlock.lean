module

public import DiskCovering.N30.Lower.Classification.OwnerBounds
public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover length_vsmul_nonneg)
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq restrictCenters sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped Classical
noncomputable section

/-- Compactness adds the exact limiting circle without exchanging the disk witnesses
with unrelated centers. The cut vertex used in a branch replacement belongs to the block. -/
theorem autonomous_closed_disk {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < 1 / 4) (A : CutData c) :
    centralDisk (1 - 2 * r) ⊆ diskUnion c r A.block := by
  intro x hx
  have hlarge : 0 < 1 - 2 * r := by linarith
  have hxlen : length x ≤ 1 - 2 * r := length_le_of_sq_le hlarge.le hx
  let S := (fun t : ℝ => vsmul t x) ⁻¹' diskUnion c r A.block
  have hclosed : IsClosed S := (diskUnion_closed c r A.block).preimage (by fun_prop [vsmul])
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ S := by
    intro t ht
    let L := t * (1 - 2 * r)
    have hLpos : 0 < L := mul_pos ht.1 hlarge
    have hLlt : L < 1 - 2 * r := by
      simpa [L] using mul_lt_mul_of_pos_right ht.2 hlarge
    have hlen : length (vsmul t x) ≤ L := by
      rw [length_vsmul_nonneg t x ht.1.le]
      exact mul_le_mul_of_nonneg_left hxlen ht.1.le
    have hmem : vsmul t x ∈ centralDisk L := by
      change sqNorm (vsmul t x) ≤ L ^ 2
      rw [← length_sq]
      exact pow_le_pow_left₀ (length_nonneg _) hlen 2
    have hh := centralDisk_subset_region A hc hLpos (by linarith [hc.1])
      (by linarith) (fun s hs => by linarith [shell_far hc hs]) hmem
    rcases hh with ⟨i, hi, hcell⟩ | ⟨_, i, hi, hd⟩
    · exact ⟨i, hi, cell_distance_le hc hcell⟩
    · exact ⟨i, (Finset.mem_inter.mp hi).1, hd⟩
  have hlim := closure_minimal hsub hclosed
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hlim
  have h1 := hlim (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  change vsmul 1 x ∈ diskUnion c r A.block at h1
  simpa only [vsmul, one_mul, Prod.mk.eta] using h1

/-- Restrict and rescale the original block disks by their actual central radius. -/
theorem block_rescaled_cover {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < 1 / 4) (A : CutData c) :
    covers A.block.card (fun i => vsmul (1 / (1 - 2 * r)) (restrictCenters c A.block i))
      (r / (1 - 2 * r)) := by
  let L := 1 - 2 * r
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨div_nonneg hc.1 hL.le, ?_⟩
  intro p hp
  have hx : vsmul L p ∈ centralDisk L := by
    change sqNorm (vsmul L p) ≤ L ^ 2
    rw [sqNorm_scale]
    simpa using mul_le_mul_of_nonneg_left ((unitDisk_iff p).mp hp) (sq_nonneg L)
  obtain ⟨i, hi, hd⟩ := autonomous_closed_disk hc hr A hx
  let j := A.block.equivFin ⟨i, hi⟩
  refine ⟨j, ?_⟩
  have hj : restrictCenters c A.block j = c i := by simp [restrictCenters, j]
  change sqDist p (vsmul (1 / L) (restrictCenters c A.block j)) ≤ (r / L) ^ 2
  rw [hj, div_pow]
  have hid : sqDist p (vsmul (1 / L) (c i)) = sqDist (vsmul L p) (c i) / L ^ 2 := by
    dsimp [sqDist, vsmul]
    field_simp [hL.ne']
  rw [hid]
  exact div_le_div_of_nonneg_right hd (sq_nonneg L)

/-- Choose an actual deep center serving the origin. Its rooted block supplies the
same physical centers for the closed inner disk and its shell. -/
theorem exists_autonomous_block {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) :
    ∃ root : InteriorVertex D.center,
      VoronoiCell D.center root.val (0, 0) ∧ root.val ∉ shellSites D.center ∧
      centralDisk (1 - 2 * D.rho) ⊆ diskUnion D.center D.rho (originalBlock root) ∧
      9 ≤ (originalBlock root).card := by
  let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
  have hr : D.rho < 1 / 4 := hU.trans (by norm_num [upperRadius, upperRadiusQ])
  obtain ⟨i, hi, hcell⟩ := deep_contains_origin (L := 1 / 4) D.covering hr
    (by norm_num) (by norm_num) (by linarith)
  have hdeep := Finset.mem_sdiff.mp hi
  let root : InteriorVertex D.center := ⟨i, hdeep.1⟩
  let A := cutData root hcell (deep_bypass D.normalizedCover)
  have hs : D.rho / (1 - 2 * D.rho) < 39 / 100 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 - 2 * D.rho)).mpr
    have hu : upperRadius < (39 / 178 : ℝ) := by norm_num [upperRadius, upperRadiusQ]
    linarith
  exact ⟨root, hcell, hdeep.2, autonomous_closed_disk D.covering hr A,
    nine_le_of_small_cover (block_rescaled_cover D.covering hr A) hs⟩

/-- Free directed edges of the complete original face family form precisely the
boundary cycles used in the owner counts. -/
theorem diagram_faces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    boundaryEdges (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) =
      outerEdges D.boundary ∧ D.faces.card + D.B + 2 = 2 * D.m :=
  ⟨full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half,
    face_count D.boundary D.normalizedCover D.rho_half⟩

end
end DiskCovering.N30.Lower.Classification
