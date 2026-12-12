module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.ShellCut
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

theorem eleven_excluded (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) : P.size≠11 := by
  intro hk
  obtain ⟨a,k,C,k0,k6,small⟩:=DiskCovering.N30.Lower.Classification.ThreeEdge.eleven_cut M P hn hb hk
  have big:=DiskCovering.N30.Lower.Classification.ThreeEdge.residual_faces M.diagram C hb (M.diagram.rho_lt.trans radius_lt_upperRadius) k0 k6
  omega

theorem no_long (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) :
    ∀ i j : Fin P.size,3≤(j-i).val → (j-i).val≤P.size-3 → ¬VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex j) := by
  intro i j lo hi adj
  obtain ⟨a,k,C,k0,_,width,inner⟩:=DiskCovering.N30.Lower.Classification.ThreeEdge.cut_of_chord M P whole (by omega)
    (DiskCovering.N30.Lower.Classification.ThreeEdge.apart_of_span (Or.inl hk) i j lo hi) adj
  have outside:=DiskCovering.N30.Lower.Classification.ThreeEdge.residual_faces M.diagram C hb (M.diagram.rho_lt.trans radius_lt_upperRadius) k0 (by omega)
  have total : (DiskCovering.N30.Lower.Classification.ThreeEdge.outsideFaces M.diagram C).card+(DiskCovering.N30.Lower.Classification.ThreeEdge.capFaces M.diagram C).card=M.diagram.faces.card:=by
    rw [DiskCovering.N30.Lower.Classification.ThreeEdge.outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have all:=(diagram_faces M.diagram).2
  omega

theorem actual_shell_count (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) :
    shellTriangles M.diagram⊆(Shell.tips M P).image P.insideFace ∧ (shellTriangles M.diagram).card≤2 := by
  have sub:=Shell.shell_faces_are_tips M P whole (Or.inl hk) (no_long M hn hb P whole hk)
  exact ⟨sub,((Finset.card_le_card sub).trans Finset.card_image_le).trans (Shell.at_most_two M P hn hb whole (Or.inl hk))⟩

/-- The full 29-site sixteen-owner reduction has one remaining root-block shape.
Its original ten rim labels surround three deep sites, with the accumulated tax
bound from the same diagram and its actual shell-tip count. -/
theorem ten_three (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∃ P : Data M.diagram.center (originalBlock M.root),DiskCovering.N30.Lower.Classification.OriginalShape.Shape M P ∧
      originalBlock M.root=Q M.diagram ∧ P.size=10 ∧ (deepSites M.diagram.center).card=3 ∧
      coreTax M.diagram<0.77 ∧ (shellTriangles M.diagram).card≤2 := by
  obtain ⟨P,S,whole,h|h⟩:=classified M hn hb
  · exact ⟨P,S,whole,h.1,h.2.1,h.2.2,(actual_shell_count M hn hb P whole h.1).2⟩
  · exact (eleven_excluded M hn hb P h.1).elim

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
