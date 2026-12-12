module

public import DiskCovering.N27.Lower.Classification.BoundaryGraph
public import DiskCovering.N27.Lower.Residual.SourceGraphMap

@[expose] public section

/-! A thin adapter from the actual supported-shell boundary to the pure
source-map checker. The graph's owner and shell labels use one injective
physical map supplied by BoundaryLabels. No ordering of the support word,
independent rod realization, or continuous energy bound is assumed. -/
namespace DiskCovering.N27.Lower.Residual.BoundaryGraphRealization

open DiskCovering.N27.Lower.Classification

def graph {b k : ℕ} (support : Fin k → Fin b) : DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph b (b+k) where
  owner := fun i => ![Classification.BoundaryGraph.ownerLabel i,
    Classification.BoundaryGraph.ownerLabel (finRotate b i)]
  adjacency := Classification.BoundaryGraph.edge support

theorem next_eq {n : ℕ} (i : Fin (n+1)) :
    finRotate (n+1) i = SourcePathDomain.Cyclic.next i := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

noncomputable section
variable {R : ℝ} {n k : ℕ} (C : ActualCompetitor R)

def realization (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k) :
    DiskCovering.N27.Lower.Residual.SourceGraphMap.Realization C (Classification.BoundaryLabels.ownerCount C hB)
      (graph (Classification.BoundaryLabels.support C hB hk)) where
  vertex := Classification.BoundaryLabels.center C hB hk
  owner := by
    intro i
    constructor
    · change Classification.BoundaryLabels.center C hB hk (Classification.BoundaryGraph.ownerLabel i) =
        DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C (Classification.BoundaryLabels.ownerCount C hB) i
      simpa only [Classification.BoundaryGraph.ownerLabel,Classification.BoundaryLabels.ownerLabel,
        DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex,Classification.BoundaryLabels.ownerIndex]
        using Classification.BoundaryLabels.center_owner C hB hk i
    · change Classification.BoundaryLabels.center C hB hk
        (Classification.BoundaryGraph.ownerLabel (finRotate (n+1) i)) =
        DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C (Classification.BoundaryLabels.ownerCount C hB)
          (SourcePathDomain.Cyclic.next i)
      rw [next_eq]
      simpa only [Classification.BoundaryGraph.ownerLabel,Classification.BoundaryLabels.ownerLabel,
        DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex,Classification.BoundaryLabels.ownerIndex]
        using Classification.BoundaryLabels.center_owner C hB hk (SourcePathDomain.Cyclic.next i)
  adjacency := by
    intro a b h
    exact Or.inr (Classification.BoundaryGraph.edge_sound C hB hk h)

theorem vertex_injective (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k) :
    Function.Injective (realization C hB hk).vertex :=
  Classification.BoundaryLabels.center_injective C hB hk

def incidence (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k)
    (data : Data) (mapping : DiskCovering.N27.Lower.Residual.SourceGraphMap.Map ((n+1)+k))
    (checked : mapping.check (graph (Classification.BoundaryLabels.support C hB hk)) data=true) :
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.Incidence C (Classification.BoundaryLabels.ownerCount C hB) data :=
  (realization C hB hk).incidence mapping data checked

theorem premises (hB : C.owners.card=n+1) (hk : C.interfaceShell.card=k)
    (data : Data) (mapping : DiskCovering.N27.Lower.Residual.SourceGraphMap.Map ((n+1)+k))
    (checked : mapping.check (graph (Classification.BoundaryLabels.support C hB hk)) data=true) :
    (incidence C hB hk data mapping checked).placement.Premises
      data C.centers C.coveringRadius :=
  (incidence C hB hk data mapping checked).premises


end
end DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
