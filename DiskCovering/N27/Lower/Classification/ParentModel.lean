module

public import DiskCovering.N27.Lower.Classification.CentralBlock
public import DiskCovering.N27.Lower.Classification.ParentDomains

@[expose] public section

namespace DiskCovering.N27.Classification

/-- The four original sets of labels determine the parent of the actual competitor. -/
noncomputable def ActualCompetitor.interfaceCounts {R : ℝ} (C : ActualCompetitor R) :
    ParentDomain :=
  ⟨C.owners.card, C.interfaceShell.card, C.blockDeep.card, C.outsideBlock.card⟩

/-- The parent and intermediate radius refer to the competitor consumed by exclusion. -/
def ParentRealization (R ρ : ℝ) (p : ↥parents) (C : ActualCompetitor R) : Prop :=
  C.coveringRadius = ρ ∧ C.interfaceCounts = p.val

end DiskCovering.N27.Classification
