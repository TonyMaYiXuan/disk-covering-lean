module

public import DiskCovering.N27.Lower.Classification.CentralBlock
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier CentralRootBlock
open CentralPatchBoundary

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The actual root block has at least three sites. -/
theorem block_card_ge_three : 3 ≤ C.block.card := by
  have hsubset : C.interfaceShell ⊆ C.block := Finset.inter_subset_left
  have hcard := Finset.card_le_card hsubset
  have hshell := C.interfaceShell_ge_seven
  omega

/-- Once every actual deep site has been shown to lie in the root block,
the common boundary construction supplies the complete rim on those labels. -/
def centralBoundary (hdeep : deepSites C.centers ⊆ C.block) :
    CentralPatchBoundary.Data C.centers C.block := by
  apply CentralPatchBoundary.of_normalizedCover C.prepared.normalizedCover C.root
  · exact (Finset.mem_sdiff.mp C.originLabel_deep).2
  · simpa [C.block_eq_original] using hdeep
  · simpa [C.block_eq_original] using C.block_card_ge_three

theorem pair_card_le_two (Q : Finset (Fin C.siteCount)) {a b : Fin C.siteCount} (hab : a ≠ b) :
    (CentralPatchIncidence.pairFaces C.centers Q a b).card ≤ 2 :=
  CentralPatchIncidence.pair_card_le_two C.prepared.normalizedCover Q hab

theorem rim_of_pair_card_one {Q : Finset (Fin C.siteCount)} {a b : Fin C.siteCount}
    (hab : a ≠ b) (hc : (CentralPatchIncidence.pairFaces C.centers Q a b).card = 1) :
    (a, b) ∈ rim C.centers Q ∨ (b, a) ∈ rim C.centers Q :=
  CentralPatchIncidence.rim_of_pair_card_one C.prepared.normalizedCover hab hc

theorem pair_card {Q : Finset (Fin C.siteCount)} {a b : Fin C.siteCount}
    (hab : a ≠ b) (hne : (CentralPatchIncidence.pairFaces C.centers Q a b).Nonempty) :
    (CentralPatchIncidence.pairFaces C.centers Q a b).card =
      if (a, b) ∈ rim C.centers Q ∨ (b, a) ∈ rim C.centers Q then 1 else 2 :=
  CentralPatchIncidence.pair_card C.prepared.normalizedCover hab hne

end
end DiskCovering.N27.Classification.ActualCompetitor
