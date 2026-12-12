module

public import DiskCovering.N30.Lower.B16.Leaf.Collar

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section

/-- Every exterior point in the sixteen-owner stratum supplies its own
oriented six-face cap and the actual cyclic position of its parent. -/
theorem marked_leaf {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16)
    (hn : M.diagram.m≤30) (x : Fin M.diagram.m) (eq : ShortCaps.annex M={x}) :
    ∃ (p : Fin M.diagram.m) (_ : DiskCovering.N30.Lower.B16.Leaf.Origin M p x),
      (∀ P : Data M.diagram.center (originalBlock M.root),∃ q,P.vertex q=p) ∧
      ∀ i j : Fin M.diagram.B,VoronoiAdjacent M.diagram.center (M.diagram.boundary.owner i) (M.diagram.boundary.owner j) →
        ShortSeparator.path M.diagram i 1=j ∨ ShortSeparator.path M.diagram j 1=i := by
  have hx : x∈ShortCaps.annex M:=by rw [eq];simp
  obtain ⟨p,hp,L⟩:=(ShortCaps.block_tree_sixteen M hb hn).2 x hx
  obtain ⟨F⟩:=DiskCovering.N30.Lower.B16.Leaf.frame M.diagram L hb hn (M.diagram.rho_lt.trans radius_lt_upperRadius)
  let A : DiskCovering.N30.Lower.B16.Leaf.Origin M p x:=⟨L,hp,eq,F,hb,hn⟩
  exact ⟨p,A,A.parent_index,fun _ _ e=>A.consecutive e⟩

end
end DiskCovering.N30.Lower.Classification
