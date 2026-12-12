module

public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepGraph

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTen

open B16.Individual.Classification DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry B16.TwoFiveStars
open scoped BigOperators Classical

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- On every original two-deep disk the deep sites are adjacent, including all pendant cases.
If both sites have degree six, both and only both deep-edge faces are charged. -/
theorem physical (hm : M.diagram.m ≤ 30) (hb : M.diagram.B = 17)
    (S : Classification.OriginalShape.Shape M P) (hk : P.size = 10) (two : (deepSites M.diagram.center).card = 2) :
    ∃ x y : Fin M.diagram.m, x ≠ y ∧ deepSites M.diagram.center = {x,y} ∧
      VoronoiAdjacent M.diagram.center x y ∧
      ((∃ z ∈ deepSites M.diagram.center, (neighbors M.diagram.center z).card ≠ 6 ∧
        0.207 ≤ ∑ f ∈ DiskCovering.N30.Lower.B17.Leaf.core M, tax M.diagram.rho f) ∨
       ((neighbors M.diagram.center x).card = 6 ∧ (neighbors M.diagram.center y).card = 6 ∧
        (DiskCovering.N30.Lower.B17.Leaf.core M).card = 12 ∧ (DiskCovering.N30.Lower.B17.Leaf.mixedTwo M x y).card = 2 ∧
        (DiskCovering.N30.Lower.B17.Leaf.shells M).card = 2)) := by
  obtain ⟨x, y, ne, pair⟩ := Finset.card_eq_two.mp two
  have adj := DeepGeometry.DeepGraph.two_adjacent M (DeepGeometry.DeepGraph.connected M hm hb) ne pair
  refine ⟨x,y,ne,pair,adj,?_⟩
  by_cases dx : (neighbors M.diagram.center x).card = 6
  · by_cases dy : (neighbors M.diagram.center y).card = 6
    · right
      obtain ⟨faces,eq,cases⟩ := DiskCovering.N30.Lower.B17.Leaf.six_account M P S hm hb hk ne pair dx dy
      have both := cases.resolve_right fun h => h.1 adj
      exact ⟨dx,dy,faces,eq.symm.trans both.2,both.2⟩
    · have mem : y ∈ deepSites M.diagram.center := by rw [pair];simp
      exact Or.inl ⟨y,mem,dy,DiskCovering.N30.Lower.B17.Leaf.core_credit M hm hb mem dy⟩
  · have mem : x ∈ deepSites M.diagram.center := by rw [pair];simp
    exact Or.inl ⟨x,mem,dx,DiskCovering.N30.Lower.B17.Leaf.core_credit M hm hb mem dx⟩

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTen
