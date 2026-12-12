module

public import DiskCovering.N30.Lower.Classification.AttachedBlock
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Exclusion
public import DiskCovering.N30.Lower.Classification.OwnerTriangle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped BigOperators Classical
noncomputable section

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) :
    originalBlock M.root=interiorSites M.diagram.center ∧ (originalBlock M.root).card=12 ∧
    ∃ P : Data M.diagram.center (originalBlock M.root),
      ((P.size=9 ∧ (deepSites M.diagram.center).card=3) ∨
       (P.size=10 ∧ (deepSites M.diagram.center).card=2)) ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card+P.size=22 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center (originalBlock M.root)).card+P.size=33 ∧
      (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1 ∧
      ∀ z∈deepSites M.diagram.center,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card≤8 := by
  let D:=M.diagram
  have hdm : D.m=29 := hm
  have hdb : D.B=17 := hb
  have lo:=twelve_le_original_block M (by omega) (by omega) (by omega)
  have total:=owner_partition D
  have sub:=originalBlock_subset M.root
  have he : originalBlock M.root=interiorSites D.center :=
    Finset.eq_of_subset_of_card_le sub (by omega)
  have hc : (originalBlock M.root).card=12 := by rw [he]; omega
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have contained : deepSites D.center⊆originalBlock M.root := by
    rw [he]; exact Finset.sdiff_subset
  let P:=of_normalizedCover D.normalizedCover M.root M.deep contained (by omega)
  have hw:=signed_carrier_winding D M.root hU contained P
  have counts:=DiskCovering.N30.Lower.Classification.TwoFanAttachments.internal_deep_count D M.root contained P
  have dom:=original_counts D M.root M.deep contained (by omega) P
  let A:=cutData M.root M.at_origin (deep_bypass D.normalizedCover)
  let : NeZero D.m:=⟨D.positive.ne'⟩
  have h8 : 8≤P.size := by rw [P.size_eq_shell_card]; exact DiskCovering.N30.Lower.Classification.ShellSamples.eight_le A D.covering hU
  have n8 : P.size≠8 := fun e => DiskCovering.N30.Lower.Classification.EightRim.impossible D hU (by omega) P e hw
  have rootDeep : M.root.val∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩
  have pos:=Finset.card_pos.mpr ⟨_,rootDeep⟩
  have noOne : (deepSites D.center).card≠1 := by
    intro one
    obtain ⟨z,hz⟩:=Finset.card_eq_one.mp one
    exact TwoFanAttached.Closed.singleton M hm (Or.inr hb) he hz
  change originalBlock M.root=interiorSites D.center ∧ (originalBlock M.root).card=12 ∧
    ∃ P : Data D.center (originalBlock M.root),
      ((P.size=9 ∧ (deepSites D.center).card=3) ∨
       (P.size=10 ∧ (deepSites D.center).card=2)) ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock M.root)).card+P.size=22 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock M.root)).card+P.size=33 ∧
      (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1 ∧
      ∀ z∈deepSites D.center,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card≤8
  refine ⟨he,hc,P,by omega,by omega,by omega,hw,?_⟩
  exact fun z hz=>DiskCovering.N30.Lower.Classification.OwnerTriangle.deep_degree_all D hm (Or.inr hb) hU hz

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
