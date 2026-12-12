module

public import DiskCovering.N30.Lower.Classification.OriginalEarPrice
public import DiskCovering.N30.Lower.Classification.OriginalShape
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork

@[expose] public section

namespace DiskCovering.N30.Lower.B17
open Root (radius_lt_upperRadius)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

noncomputable section

namespace Shape

def wholeCounts (k d : ℕ) : Prop :=
  (k = 9 ∧ d = 4) ∨ (k = 10 ∧ d = 3) ∨ (k = 11 ∧ d = 2) ∨ (k = 12 ∧ d = 1)

def leafCounts (k d : ℕ) : Prop :=
  (k = 9 ∧ d = 3) ∨ (k = 10 ∧ d = 2) ∨ (k = 11 ∧ d = 1)

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The seven original shell/deep counts retain the actual attached site and its parent. -/
theorem physical (hm : M.diagram.m = 30) (hb : M.diagram.B = 17) :
    ∃ P : Data M.diagram.center (originalBlock M.root), Classification.OriginalShape.Shape M P ∧
      ears M.diagram ≤ 2 ∧
      ((originalBlock M.root = M.diagram.interiorSites ∧
        wholeCounts P.size (deepSites M.diagram.center).card) ∨
       (∃ x p : Fin M.diagram.m, Classification.ShortCaps.annex M = {x} ∧ p ∈ originalBlock M.root ∧
        Classification.ShortCaps.PhysicalLeaf M.diagram p x ∧
        ((neighbors M.diagram.center x).card = 4 ∨ (neighbors M.diagram.center x).card = 5) ∧
        leafCounts P.size (deepSites M.diagram.center).card)) := by
  obtain ⟨P, shape⟩ := Classification.OriginalShape.exists_shape M hm.le (by omega) (by omega)
  obtain ⟨small, _, attached⟩ :=
    Classification.ShortCaps.upper_owner_block_tree M ⟨by omega, by omega⟩ hm.le
  have earLimit := Classification.OriginalEarPrice.seventeen_at_most_two M.diagram M.root hm.le hb
    (M.diagram.rho_lt.trans radius_lt_upperRadius)
  refine ⟨P, shape, earLimit, ?_⟩
  have low := shape.lower
  have positive := shape.deep_pos
  have total := shape.total
  by_cases zero : (Classification.ShortCaps.annex M).card = 0
  · left
    have empty : Classification.ShortCaps.annex M = ∅ := Finset.card_eq_zero.mp zero
    constructor
    · apply Finset.Subset.antisymm (originalBlock_subset M.root)
      intro x hx
      by_contra outside
      have mem : x ∈ Classification.ShortCaps.annex M := Finset.mem_sdiff.mpr ⟨hx, outside⟩
      rw [empty] at mem
      exact Finset.notMem_empty x mem
    · unfold wholeCounts
      omega
  · right
    have one : (Classification.ShortCaps.annex M).card = 1 := by omega
    obtain ⟨x, singleton⟩ := Finset.card_eq_one.mp one
    have member : x ∈ Classification.ShortCaps.annex M := by rw [singleton]; simp
    obtain ⟨p, parent, leaf, degree⟩ := attached x member
    refine ⟨x, p, singleton, parent, leaf, degree, ?_⟩
    unfold leafCounts
    omega

/-- Euler's equation expresses the number of original central faces in each of the seven cases. -/
theorem central_faces {P : Data M.diagram.center (originalBlock M.root)}
    (shape : Classification.OriginalShape.Shape M P) :
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card + 2 =
      P.size + 2 * (deepSites M.diagram.center).card := by
  have faces := shape.faces
  have partition := shape.partition
  omega

/-- The numbered Hermitian form uses seventeen switches, thirty physical centers, and forty-one faces. -/
theorem network_counts (hm : M.diagram.m = 30) (hb : M.diagram.B = 17) :
    Fintype.card M.diagram.Face = 41 ∧
    Fintype.card (Classification.UnifiedKernels.OriginalNetwork.Slot M.diagram) = 88 ∧
    Fintype.card (Classification.UnifiedKernels.OriginalNetwork.Rod M.diagram) = 157 := by
  have faces := Classification.UnifiedKernels.OriginalNetwork.face_count M.diagram
  have slots := Classification.UnifiedKernels.OriginalNetwork.slot_count M.diagram
  have rods := Classification.UnifiedKernels.OriginalNetwork.rod_count M.diagram
  omega

end Shape
end
end DiskCovering.N30.Lower.B17
