module

public import DiskCovering.N27.Lower.Classification.BoundaryGraph
public import DiskCovering.N27.Lower.Residual.SourceGraphMap

@[expose] public section

/-! A thin adapter from the actual supported-shell boundary to the pure
source-map checker. The graph's owner and shell labels use one injective
physical map supplied by BoundaryLabels. No ordering of the support word,
independent rod realization, or continuous energy bound is assumed. -/
namespace DiskCovering.N27.Residual.BoundaryGraphRealization

open Classification

def graph {b k : ℕ} (support : Fin k → Fin b) : SourceGraphMap.Graph b (b+k) where
  owner := fun i => ![BoundaryGraph.ownerLabel i,
    BoundaryGraph.ownerLabel (finRotate b i)]
  adjacency := BoundaryGraph.edge support

theorem next_eq {n : ℕ} (i : Fin (n+1)) :
    finRotate (n+1) i = SourcePathDomain.Cyclic.next i := by
  apply Fin.ext
  rw [FiniteDirectedCycles.finRotate_val]
  rfl

noncomputable section
variable {R : ℝ} {n k : ℕ} (C : ActualCompetitor R)

def realization (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k) :
    SourceGraphMap.Realization C (BoundaryLabels.ownerCount C hB)
      (graph (BoundaryLabels.support C hB hk)) where
  vertex := BoundaryLabels.center C hB hk
  owner := by
    intro i
    constructor
    · change BoundaryLabels.center C hB hk (BoundaryGraph.ownerLabel i) =
        CompetitorGeometry.owner C (BoundaryLabels.ownerCount C hB) i
      simpa only [BoundaryGraph.ownerLabel,BoundaryLabels.ownerLabel,
        CompetitorGeometry.owner,CompetitorGeometry.cycleIndex,BoundaryLabels.ownerIndex]
        using BoundaryLabels.center_owner C hB hk i
    · change BoundaryLabels.center C hB hk
        (BoundaryGraph.ownerLabel (finRotate (n+1) i)) =
        CompetitorGeometry.owner C (BoundaryLabels.ownerCount C hB)
          (SourcePathDomain.Cyclic.next i)
      rw [next_eq]
      simpa only [BoundaryGraph.ownerLabel,BoundaryLabels.ownerLabel,
        CompetitorGeometry.owner,CompetitorGeometry.cycleIndex,BoundaryLabels.ownerIndex]
        using BoundaryLabels.center_owner C hB hk (SourcePathDomain.Cyclic.next i)
  adjacency := by
    intro a b h
    exact Or.inr (BoundaryGraph.edge_sound C hB hk h)

theorem vertex_injective (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k) :
    Function.Injective (realization C hB hk).vertex :=
  BoundaryLabels.center_injective C hB hk

def incidence (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k)
    (data : Data) (mapping : SourceGraphMap.Map ((n+1)+k))
    (checked : mapping.check (graph (BoundaryLabels.support C hB hk)) data=true) :
    CompetitorGeometry.Incidence C (BoundaryLabels.ownerCount C hB) data :=
  (realization C hB hk).incidence mapping data checked

theorem premises (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k)
    (data : Data) (mapping : SourceGraphMap.Map ((n+1)+k))
    (checked : mapping.check (graph (BoundaryLabels.support C hB hk)) data=true) :
    (incidence C hB hk data mapping checked).placement.Premises
      data C.centers C.coveringRadius :=
  (incidence C hB hk data mapping checked).premises


end
end DiskCovering.N27.Residual.BoundaryGraphRealization
