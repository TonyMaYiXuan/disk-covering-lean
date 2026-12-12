module

public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Exclusion
public import DiskCovering.N30.Lower.Classification.OwnerRim
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Obstruction
public import DiskCovering.N30.Lower.Classification.TwoFanClosure

@[expose] public section

namespace DiskCovering.N30.Lower.Classification

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

theorem twelve_block_or_four {ρ : ℝ} (M : StrictModel ρ)
    (hN : M.diagram.m≤30) (lo : 15≤M.diagram.B) (hi : M.diagram.B≤19) :
    12≤(originalBlock M.root).card ∨
      (M.diagram.m=30 ∧ M.diagram.B=15 ∧ (originalBlock M.root).card=11) := by
  have hsize:=M.block_size
  by_cases big : 12≤(originalBlock M.root).card
  · exact Or.inl big
  have h11 : (originalBlock M.root).card=11 := by omega
  by_cases thin : M.diagram.m<M.diagram.B+(originalBlock M.root).card+4
  · exact (TwoFanClosure.long_excluded M hi (TwoFanAttached.eleven_long M hN hi h11 thin)).elim
  · right; omega

/-- All strict remaining diagrams have at least twelve sites in their actual original block. -/
theorem twelve_le_original_block {ρ : ℝ} (M : StrictModel ρ)
    (hN : M.diagram.m≤30) (lo : 15≤M.diagram.B) (hi : M.diagram.B≤19) :
    12≤(originalBlock M.root).card := by
  rcases twelve_block_or_four M hN lo hi with H|⟨_,hB,h11⟩
  · exact H
  · exact (TwoFanSatellite.fifteen M hN hB.le h11).elim

/-- For the surviving 29-site case and the 30-site B16–B18 cases, the original block
has twelve sites and possibly more. Count the actual labels outside it. -/
theorem attachments_budget {ρ : ℝ} (M : StrictModel ρ)
    (hN : M.diagram.m≤30) (lo : 15≤M.diagram.B) (hi : M.diagram.B≤18) :
    12≤(originalBlock M.root).card ∧
      (M.diagram.interiorSites \ originalBlock M.root).card + 12 + M.diagram.B ≤ M.diagram.m := by
  have h12 := twelve_le_original_block M hN lo (by omega)
  have hc:=Finset.card_sdiff_add_card_eq_card (originalBlock_subset M.root)
  have ht:=owner_partition M.diagram
  refine ⟨h12,?_⟩
  change (interiorSites M.diagram.center \ originalBlock M.root).card + 12 + M.diagram.B ≤ M.diagram.m
  omega

end DiskCovering.N30.Lower.Classification
