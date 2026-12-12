module

public import DiskCovering.N30.Lower.B18.OneDeep.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Planar.B18Actual
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

/-- The nine-shell branch uses three distinct actual deep sites and thirteen central faces. -/
structure NineFacts {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) : Prop where
  size : P.size = 9
  deep : ∃ x y z : Fin M.diagram.m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    deepSites M.diagram.center = {x, y, z}
  faces : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card = 13
  edges : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center (originalBlock M.root)).card = 24

/-- The ten-shell branch uses the two original intersecting deep disks. -/
structure TenFacts {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) : Prop where
  size : P.size = 10
  deep : ∃ x y : Fin M.diagram.m, x ≠ y ∧ deepSites M.diagram.center = {x, y} ∧
    length (M.diagram.center x) < 1 - 3 * M.diagram.rho ∧
    length (M.diagram.center y) < 1 - 3 * M.diagram.rho ∧
    length (vsub (M.diagram.center x) (M.diagram.center y)) ≤ 2 * M.diagram.rho
  faces : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card = 12
  edges : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center (originalBlock M.root)).card = 23

/-- On the original diagram all twelve interior sites belong to a single root block.
The two alternatives preserve its actual boundary, face set and edge set. -/
theorem physical_shape {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m = 30)
    (hb : M.diagram.B = 18) :
    ∃ P, Classification.OriginalShape.Shape M P ∧
      originalBlock M.root = interiorSites M.diagram.center ∧
      (originalBlock M.root).card = 12 ∧ Classification.ShortCaps.annex M = ∅ ∧
      (NineFacts M P ∨ TenFacts M P) := by
  obtain ⟨P, S, whole, alternatives⟩ := DiskCovering.N30.Lower.B18.OneDeep.physical M hm hb
  have twelve : (originalBlock M.root).card = 12 := by
    have count := S.partition
    rcases alternatives with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> omega
  have empty : Classification.ShortCaps.annex M = ∅ := by
    apply Finset.card_eq_zero.mp
    have total := S.total
    have count := S.partition
    omega
  refine ⟨P, S, whole, twelve, empty, ?_⟩
  have faces := S.faces
  have edges := S.edges
  rcases alternatives with ⟨nine, three⟩ | ⟨ten, two⟩
  · exact Or.inl ⟨nine, Finset.card_eq_three.mp three, by omega, by omega⟩
  · obtain ⟨x, y, distinct, labels⟩ := Finset.card_eq_two.mp two
    obtain ⟨lowx, lowy, meet⟩ := DiskCovering.N30.Lower.B18.OneDeep.two_physical M hm hb labels
    exact Or.inr ⟨ten, ⟨x, y, distinct, labels, lowx, lowy, meet⟩, by omega, by omega⟩

end DiskCovering.N30.Lower.B18.Planar.B18Actual
