module

public import DiskCovering.N27.Lower.Classification.Competitor
public import DiskCovering.Geometry.CentralPatch.CentralRootBlock

@[expose] public section

/-!
# The autonomous block on actual nonowner labels

The closed central disk is covered by original disks in the root block.
Cut-branch replacement introduces no new center.  The interface shell below
is `block ∩ shellSites`; this file does not identify it with a simple polygon
or with the shell of the later owner-central triangulation.
-/

namespace DiskCovering.N27.Classification

open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier CentralPatchBarrier

noncomputable section

def centralRadius : ℝ := 1 - 2 * upperRadius

theorem centralRadius_pos : 0 < centralRadius := by
  norm_num [centralRadius, upperRadius, upperRadiusQ]

theorem centralRadius_le_one : centralRadius ≤ 1 := by
  norm_num [centralRadius, upperRadius, upperRadiusQ]

theorem upperRatio_lt : upperRadius / centralRadius < 43 / 100 := by
  norm_num [centralRadius, upperRadius, upperRadiusQ]

/-- Every point in the barrier region is served by an ORIGINAL block disk.
In particular, the auxiliary pieces used in the barrier proof do not enlarge
the family of centers. -/
theorem region_subset_original_disks {n : ℕ} {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r) :
    D.region r L ⊆ diskUnion c r D.block := by
  intro x hx
  rcases hx with hcell | hextra
  · obtain ⟨i, hi, hxi⟩ := hcell
    exact ⟨i, hi, cell_distance_le hc hxi⟩
  · obtain ⟨i, hi, hdist⟩ := hextra.2
    exact ⟨i, (Finset.mem_inter.mp hi).1, hdist⟩

theorem centralDisk_subset_original_disks {n : ℕ} [NeZero n]
    {c : Fin n → Point} (D : CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L + 2 * r < 1)
    (hshell : ∀ s ∈ shellSites c, r < length (c s)) :
    centralDisk L ⊆ diskUnion c r D.block :=
  (centralDisk_subset_region D hc hL0 hL1 hmargin hshell).trans
    (region_subset_original_disks D hc)

def blockCenters {n : ℕ} {c : Fin n → Point} (D : CutData c) (L : ℝ) :
    Fin D.block.card → Point :=
  fun i => vsmul (1 / L) (restrictCenters c D.block i)

/-- An autonomous cover of the entire closed central disk, expressed at
unit scale.  The restriction map is a bijection with the original block labels. -/
theorem original_block_cover {n : ℕ} [NeZero n] {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L + 2 * r < 1)
    (hshell : ∀ s ∈ shellSites c, r < length (c s)) :
    covers D.block.card (blockCenters D L) (r / L) := by
  classical
  refine ⟨div_nonneg hc.1 hL0.le, ?_⟩
  intro p hp
  let x := vsmul L p
  have hx : x ∈ centralDisk L := by
    change sqNorm (vsmul L p) ≤ L ^ 2
    rw [sqNorm_scale]
    have hpNorm := (unitDisk_iff p).mp hp
    nlinarith [mul_le_mul_of_nonneg_left hpNorm (sq_nonneg L)]
  obtain ⟨i, hi, hdist⟩ :=
    centralDisk_subset_original_disks D hc hL0 hL1 hmargin hshell hx
  let j : Fin D.block.card := D.block.equivFin ⟨i, hi⟩
  have hj : blockCenters D L j = vsmul (1 / L) (c i) := by
    simp [blockCenters, restrictCenters, j]
  refine ⟨j, ?_⟩
  rw [hj]
  have heq : sqDist p (vsmul (1 / L) (c i)) = sqDist x (c i) / L ^ 2 := by
    dsimp [x, sqDist, vsmul]
    field_simp [ne_of_gt hL0]
  rw [heq, div_pow]
  exact div_le_div_of_nonneg_right hdist (sq_nonneg L)

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

theorem central_margin : centralRadius + 2 * C.coveringRadius < 1 := by
  dsimp [centralRadius]
  linarith [C.below_upper]

theorem central_ratio_lt : C.coveringRadius / centralRadius < 43 / 100 := by
  exact (div_lt_div_of_pos_right C.below_upper centralRadius_pos).trans upperRatio_lt

theorem shell_farther_than_radius (i : Fin C.siteCount)
    (hi : i ∈ shellSites C.centers) : C.coveringRadius < length (C.centers i) := by
  have hfar := shell_far C.prepared.cover hi
  linarith [C.radius_lt_quarter]

theorem deep_origin_exists :
    ∃ i ∈ deepSites C.centers, VoronoiCell C.centers i (0, 0) := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact deep_contains_origin C.prepared.cover C.radius_lt_quarter
    centralRadius_pos centralRadius_le_one C.central_margin

def originLabel : Fin C.siteCount := C.deep_origin_exists.choose

theorem originLabel_deep : C.originLabel ∈ deepSites C.centers :=
  C.deep_origin_exists.choose_spec.1

theorem originLabel_cell : VoronoiCell C.centers C.originLabel (0, 0) :=
  C.deep_origin_exists.choose_spec.2

def root : CentralRootBlock.InteriorVertex C.centers :=
  ⟨C.originLabel, (Finset.mem_sdiff.mp C.originLabel_deep).1⟩

def cutData : CutData C.centers :=
  CentralRootBlock.cutData C.root C.originLabel_cell
    (CentralRootBlock.deep_bypass C.prepared.normalizedCover)

def block : Finset (Fin C.siteCount) := C.cutData.block
def interfaceShell : Finset (Fin C.siteCount) := C.cutData.blockShell
def blockDeep : Finset (Fin C.siteCount) := C.block \ shellSites C.centers
def outsideBlock : Finset (Fin C.siteCount) := C.nonowners \ C.block

theorem block_eq_original : C.block = CentralRootBlock.originalBlock C.root := rfl

theorem block_subset_nonowners : C.block ⊆ C.nonowners := C.cutData.interior

theorem originLabel_mem_block : C.originLabel ∈ C.block := C.cutData.origin_mem

theorem originLabel_mem_blockDeep : C.originLabel ∈ C.blockDeep := by
  exact Finset.mem_sdiff.mpr
    ⟨C.originLabel_mem_block, (Finset.mem_sdiff.mp C.originLabel_deep).2⟩

theorem blockDeep_pos : 1 ≤ C.blockDeep.card := by
  exact Finset.card_pos.mpr ⟨C.originLabel, C.originLabel_mem_blockDeep⟩

theorem autonomous_block_cover :
    covers C.block.card (blockCenters C.cutData centralRadius)
      (C.coveringRadius / centralRadius) := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact original_block_cover C.cutData C.prepared.cover centralRadius_pos
    centralRadius_le_one C.central_margin C.shell_farther_than_radius

theorem interfaceShell_add_deep :
    C.interfaceShell.card + C.blockDeep.card = C.block.card := by
  classical
  have hsd : C.blockDeep = C.block \ C.interfaceShell := by
    ext i
    simp [blockDeep, interfaceShell, CentralPatchBarrier.CutData.blockShell, block]
  rw [hsd]
  have hsub : C.interfaceShell ⊆ C.block := Finset.inter_subset_left
  simpa [Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hsub

theorem block_add_outside :
    C.block.card + C.outsideBlock.card = C.nonowners.card := by
  classical
  simpa [outsideBlock, Nat.add_comm] using
    Finset.card_sdiff_add_card_eq_card C.block_subset_nonowners

theorem actual_four_part_budget :
    C.owners.card + C.interfaceShell.card + C.blockDeep.card +
      C.outsideBlock.card ≤ 27 := by
  have hparts := C.interfaceShell_add_deep
  have hout := C.block_add_outside
  have hbudget : C.owners.card + C.nonowners.card ≤ 27 := by
    change (unitBoundaryCells C.centers).card + (interiorSites C.centers).card ≤ 27
    rw [boundary_card_add_interior_card C.centers]
    exact C.prepared.within_budget
  omega

/-- The current public barrier proves seven interface labels.  This is kept
under its correct name and is not substituted for the sharp 8/9 shell bounds
required by the owner-central parent-domain proof. -/
theorem interfaceShell_ge_seven : 7 ≤ C.interfaceShell.card := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  apply seven_block_shell C.cutData C.prepared.cover centralRadius_pos
    centralRadius_le_one C.central_margin C.shell_farther_than_radius
  have hr0 : 0 ≤ C.coveringRadius / centralRadius :=
    div_nonneg C.radius_nonneg centralRadius_pos.le
  have hr := C.central_ratio_lt
  nlinarith

end ActualCompetitor




end
end DiskCovering.N27.Classification
