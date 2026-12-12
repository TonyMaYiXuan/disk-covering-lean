module

public import DiskCovering.N25.Lower.Classification.CentralPatch
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment

@[expose] public section

/-! The actual central block, with at least eight sites, contains every deep site.
Only the proved eleven-point interior bound and four-neighbor geometry are
used; no separate outer-block topology is assumed. -/

namespace DiskCovering.N25.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section

theorem Prepared25.deep_in_centralBlock {ρ : ℝ} (C : Prepared25 ρ) :
    deepSites C.center⊆C.centralBlock := by
  have hcount : (interiorSites C.center).card<
      (originalBlock C.originSite).card+4 := by
    have hupper := C.interior_at_most_eleven
    have hlower := C.central_block_eight
    change 8≤(originalBlock C.originSite).card at hlower
    omega
  exact all_deep_in_originalBlock C.normalizedCover C.private_points C.originSite hcount

theorem Prepared25.outside_centralBlock_shell {ρ : ℝ} (C : Prepared25 ρ)
    {i : Fin C.m} (hi : i∈interiorSites C.center) (hout : i∉C.centralBlock) :
    i∈shellSites C.center := by
  by_contra hnot
  exact hout (C.deep_in_centralBlock (Finset.mem_sdiff.mpr ⟨hi,hnot⟩))

/-- The central block's nonshell labels are exactly the original deep
labels, in both directions. -/
theorem Prepared25.centralBlock_sdiff_shell {ρ : ℝ} (C : Prepared25 ρ) :
    C.centralBlock \ shellSites C.center=deepSites C.center := by
  ext i
  constructor
  · intro hi
    have hh := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨C.centralCutData.interior hh.1,hh.2⟩
  · intro hi
    have hh := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨C.deep_in_centralBlock hi,hh.2⟩

theorem Prepared25.central_layers_card {ρ : ℝ} (C : Prepared25 ρ) :
    C.centralShell.card+(deepSites C.center).card=C.centralBlock.card := by
  classical
  have hsum := Finset.card_sdiff_add_card_inter C.centralBlock (shellSites C.center)
  rw [C.centralBlock_sdiff_shell] at hsum
  change (deepSites C.center).card+C.centralShell.card=C.centralBlock.card at hsum
  omega

theorem Prepared25.outside_centralBlock_at_most_three {ρ : ℝ} (C : Prepared25 ρ) :
    (interiorSites C.center \ C.centralBlock).card≤3 := by
  have hsum := Finset.card_sdiff_add_card_eq_card C.centralCutData.interior
  change (interiorSites C.center \ C.centralBlock).card + C.centralBlock.card =
    (interiorSites C.center).card at hsum
  have hlow := C.central_block_eight
  have hhigh := C.interior_at_most_eleven
  omega


end
end DiskCovering.N25.Lower.Classification
