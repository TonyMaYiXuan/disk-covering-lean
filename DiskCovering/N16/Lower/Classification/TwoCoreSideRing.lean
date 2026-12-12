module

public import DiskCovering.N16.Lower.Classification.ActualSideRingWeight
public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryWeight

@[expose] public section

/-! Apply the side-boundary cancellation to the actual boundary owners of
the same two-core input. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem twoCore_side_ring_weight_zero (ρ : ℝ) (s : TwoCoreInput ρ)
    (faces : Finset (VoronoiFace s.centers)) {n : ℕ} (hn : 3 ≤ n)
    (b : Fin n → Fin 16) (hb : Function.Injective b)
    (hboundary : ∀ i, (b i).val < s.B)
    (hadj : ∀ i, (actualLinkSkeleton s.centers).Adj (b i) (b (finRotate n i)))
    (hparity : ∀ e : ActualEdge s.centers,
      (∑ f ∈ faces, actualEdgeFaceBoundary f e) ≠ 0 ↔
        ∃ i : Fin n, e.val = s(b i,b (finRotate n i)))
    (hzero : (∑ i : Fin n, signedIncrement (s.centers (b i))
      (s.centers (b (finRotate n i)))) = 0) :
    (∑ e ∈ actualDirectedBoundary faces, boundaryAngleWeight s.centers e) = 0 := by
  apply actualSide_ring_weight_zero s.general_position.distinct s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple faces hn b hb hadj
    hparity ?_ hzero
  intro i
  exact twoCore_boundary_adj_weight ρ s (b i) (b (finRotate n i)) (hboundary i) (hadj i)

end
end DiskCovering.N16.Lower.Classification
