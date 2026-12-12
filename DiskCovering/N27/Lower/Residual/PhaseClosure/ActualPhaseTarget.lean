module

public import DiskCovering.N27.Lower.Classification.ActualGraphFilters
public import DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

@[expose] public section

/-! One physical target interface for all four parents. The same map of
27 labels is used by phase sources, necessary subnets, source paths and
the B17 prefix. This interface carries actual adjacencies and constructs
their realization; it does not assume a finite frontier or source hit. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open scoped Classical
noncomputable section
variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)
  (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)

def target (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) : Target (n+1) 27 where
  owner := fun i => Fin.cast hsize (Classification.ActualPhaseNetwork.ownerLabel C D
    (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C hcount i))
  edge := fun a b => decide (VoronoiAdjacent C.centers
    (Classification.ActualPhaseNetwork.site27 C D hsize a) (Classification.ActualPhaseNetwork.site27 C D hsize b))

theorem edge_iff (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) (a b : Fin 27) :
    (target C D hcount hsize).edge a b = true ↔
      VoronoiAdjacent C.centers (Classification.ActualPhaseNetwork.site27 C D hsize a)
        (Classification.ActualPhaseNetwork.site27 C D hsize b) := by
  simp only [target,decide_eq_true_eq]

/-- There is no independent point map at the source stage. Its target
realization is the original owner/shell/deep map by definition. -/
def realization (hcount : C.ownerCycle.count = n+1)
    (hsize : C.ownerCycle.count+(D.size+C.blockDeep.card) = 27) :
    Realization C hcount (target C D hcount hsize) where
  site := Classification.ActualPhaseNetwork.site27 C D hsize
  injective := Classification.ActualPhaseNetwork.site27_injective C D hsize
  owner_eq := by
    intro i
    have hi : Fin.cast hsize.symm (Fin.cast hsize (Classification.ActualPhaseNetwork.ownerLabel C D
        (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C hcount i))) =
        Classification.ActualPhaseNetwork.ownerLabel C D (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C hcount i) := by
      apply Fin.ext
      rfl
    change Classification.ActualPhaseNetwork.site C D (Fin.cast hsize.symm
      (Fin.cast hsize (Classification.ActualPhaseNetwork.ownerLabel C D
        (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C hcount i)))) = _
    rw [hi]
    exact Classification.ActualPhaseNetwork.owner_competitorGeometry C D hcount i
  adjacent := by
    intro a b he _
    exact (edge_iff C D hcount hsize a b).mp he

/-- This is the common actual 27-label cardinal fact, separately from
each parent's finite central catalog. -/
theorem siteCount_of_parent (p : ParentDomain)
    (hp : p = DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first ∨ p = DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.second ∨ p = DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third ∨ p = DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.fourth)
    (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C p) : C.siteCount = 27 := by
  have htotal : C.owners.card + C.interfaceShell.card + C.blockDeep.card +
      C.outsideBlock.card = C.siteCount := by
    have hs := C.interfaceShell_add_deep
    have ho := C.block_add_outside
    have hn : C.owners.card + C.nonowners.card = C.siteCount :=
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card C.centers
    omega
  rcases h with ⟨hB, hk, hd, ha⟩
  rw [hB, hk, hd, ha] at htotal
  rcases hp with rfl | rfl | rfl | rfl <;> exact htotal.symm




end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget
