module

public import DiskCovering.N25.Lower.Classification.Layers
public import DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.N25.Lower.Classification.OuterQuota

@[expose] public section

/-! The central barrier with the original 25-disk radius constants.
`CutData` is an explicit graph object; this adapter does not assume that
an arbitrary face table is the canonical central block. -/

namespace DiskCovering.N25.Lower.Classification
open Root (radius_lt_quarter radius_lt_upper)
open DiskCovering.Geometry.Basic (length sqNorm vsmul)
open DiskCovering.Geometry.Radial (radialProjectionAt radialProjectionAt_rescale)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CutBranchReplacement DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
open scoped Classical
noncomputable section

theorem Prepared25.central_margin {ρ : ℝ} (C : Prepared25 ρ) :
    (centralRadius : ℝ)+2*ρ<1 := by
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  have he : (centralRadius : ℝ)=1-2*(AngularCaps.upper : ℝ) := by
    simp [centralRadius]
  linarith

theorem Prepared25.shell_center_outside {ρ : ℝ} (C : Prepared25 ρ)
    {i : Fin C.m} (hi : i∈shellSites C.center) : ρ<length (C.center i) := by
  have hr : ρ<1/4 := C.radius_lt.trans radius_lt_quarter
  have hs := shell_far C.cover hi
  linarith

theorem Prepared25.central_ratio_small {ρ : ℝ} (C : Prepared25 ρ) :
    4*(ρ/(centralRadius : ℝ))^2<431/500 := by
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  have hrat : (4 : ℝ)*((AngularCaps.upper : ℝ)/(centralRadius : ℝ))^2<431/500 := by
    norm_num [AngularCaps.upper, centralRadius]
  have hdiv := (div_lt_div_iff_of_pos_right hL).mpr hU
  have hnonneg : 0≤ρ/(centralRadius : ℝ) := div_nonneg C.cover.1 hL.le
  nlinarith

/-- A genuine branch of the original interior adjacency graph is replaced
only on the central disk, and by its original separating disk. -/
theorem Prepared25.central_branch_replacement {ρ : ℝ} (C : Prepared25 ρ)
    (s start z₀ : Fin C.m) (hs : s∈shellSites C.center)
    (hz₀ : z₀∈interiorSites C.center)
    (hzCell : VoronoiCell C.center z₀ (0,0))
    (hseparate : ¬Relation.ReflTransGen (edgeWithout C.center s) start z₀)
    {x : Point} (hx : x∈DiskCovering.Geometry.CentralPatch.StarBoundaryCover.cellUnion C.center (branch C.center s start))
    (hxL : length x≤(centralRadius : ℝ)) : sqDist x (C.center s)≤ρ^2 := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  exact branch_replacement C.cover
    (by exact_mod_cast central_constants.1)
    (by exact_mod_cast central_constants.2.1)
    C.central_margin s start z₀ (C.shell_center_outside hs)
    hz₀ hzCell hseparate hx hxL

/-- Seven shell labels are forced inside the same specified block.  The
finite graph constructor for `D` is kept visible as a separate obligation. -/
theorem Prepared25.central_block_shell_seven {ρ : ℝ} (C : Prepared25 ρ)
    (D : CutData C.center) : 7≤D.blockShell.card := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  exact seven_block_shell D C.cover
    (by exact_mod_cast central_constants.1)
    (by exact_mod_cast central_constants.2.1)
    C.central_margin (fun s hs => C.shell_center_outside hs)
    C.central_ratio_small

theorem Prepared25.block_projected_cover {ρ : ℝ} (C : Prepared25 ρ)
    (D : CutData C.center) :
    ∀ x : Point, sqNorm x=1 → ∃ i∈D.blockShell,
      sqDist x (projectedSite C i)≤(centralRatio : ℝ)^2 := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  intro x hx
  obtain ⟨i,hi,hix⟩ := projected_circle_cover D C.cover hL
    (by exact_mod_cast central_constants.2.1) C.central_margin
    (fun s hs => C.shell_center_outside hs) x hx
  have he : vsmul (1/(centralRadius : ℝ))
      (radialProjectionAt (centralRadius : ℝ) (C.center i))=projectedSite C i := by
    simpa only [projectedSite] using radialProjectionAt_rescale hL (C.center i)
  rw [he] at hix
  have hratio : ρ/(centralRadius : ℝ)≤(centralRatio : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hU.le hL.le
    simpa [centralRatio] using hdiv
  have hr0 := div_nonneg C.cover.1 hL.le
  exact ⟨i,hi,hix.trans (by nlinarith)⟩

theorem Prepared25.block_shell_neighbor_quota {ρ : ℝ} (C : Prepared25 ρ)
    (D : CutData C.center) {i : Fin C.m} (hi : i∈D.blockShell) :
    (D.blockShell.filter (VoronoiAdjacent C.center i)).card+4≤D.blockShell.card := by
  apply DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount.neighbor_quota D.blockShell (projectedSite C)
    (VoronoiAdjacent C.center) central_ratio_conditions (C.block_projected_cover D)
    (fun j hj => hj.1 rfl)
    (fun j _ k _ hjk => C.projected_adjacent_close hjk) hi
  exact C.projected_shell_far (Finset.mem_inter.mp hi).2

theorem Prepared25.block_outer_neighbor_quota {ρ : ℝ} (C : Prepared25 ρ)
    (D : CutData C.center) {o : Fin C.m} (ho : o∈unitBoundaryCells C.center) :
    (D.blockShell.filter (VoronoiAdjacent C.center o)).card+5≤D.blockShell.card :=
  C.outer_quota_of_circle_cover D.blockShell (C.block_projected_cover D) ho

def Prepared25.originSite {ρ : ℝ} (C : Prepared25 ρ) :
    DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.center :=
  ⟨Classical.choose C.deep_origin,
    (Finset.mem_sdiff.mp (Classical.choose_spec C.deep_origin).1).1⟩

theorem Prepared25.originSite_cell {ρ : ℝ} (C : Prepared25 ρ) :
    VoronoiCell C.center C.originSite.val (0,0) :=
  (Classical.choose_spec C.deep_origin).2

theorem Prepared25.originSite_deep {ρ : ℝ} (C : Prepared25 ρ) :
    C.originSite.val∈deepSites C.center := (Classical.choose_spec C.deep_origin).1

/-- The block and every separator are constructed from the actual cover.
No supplied CutData or bypass hypothesis remains at this interface. -/
def Prepared25.centralCutData {ρ : ℝ} (C : Prepared25 ρ) : CutData C.center :=
  DiskCovering.Geometry.CentralPatch.CentralRootBlock.cutData C.originSite C.originSite_cell
    (DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_bypass C.normalizedCover)

def Prepared25.centralBlock {ρ : ℝ} (C : Prepared25 ρ) : Finset (Fin C.m) :=
  C.centralCutData.block

def Prepared25.centralShell {ρ : ℝ} (C : Prepared25 ρ) : Finset (Fin C.m) :=
  C.centralCutData.blockShell

theorem Prepared25.central_shell_seven {ρ : ℝ} (C : Prepared25 ρ) :
    7≤C.centralShell.card := C.central_block_shell_seven C.centralCutData

theorem Prepared25.central_origin_mem {ρ : ℝ} (C : Prepared25 ρ) :
    C.originSite.val∈C.centralBlock := C.centralCutData.origin_mem

theorem Prepared25.central_block_eight {ρ : ℝ} (C : Prepared25 ρ) :
    8≤C.centralBlock.card := by
  have hnot : C.originSite.val∉C.centralShell := by
    intro h
    exact (Finset.mem_sdiff.mp C.originSite_deep).2 (Finset.mem_inter.mp h).2
  have hsub : insert C.originSite.val C.centralShell⊆C.centralBlock :=
    Finset.insert_subset C.central_origin_mem (Finset.inter_subset_left)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  have hs := C.central_shell_seven
  omega

theorem Prepared25.central_block_at_most_eleven {ρ : ℝ} (C : Prepared25 ρ) :
    C.centralBlock.card≤11 :=
  (Finset.card_le_card C.centralCutData.interior).trans C.interior_at_most_eleven


end
end DiskCovering.N25.Lower.Classification
