module

public import DiskCovering.N27.Lower.Classification.DeepContainment
public import DiskCovering.N27.Lower.Classification.ParentModel

@[expose] public section

/-! Exact final obligations. These are DEFINITIONS of the requested goals,
not axioms, admitted theorems, or hypotheses smuggled into a closure theorem.
The count-only proofs are supplied by PhaseClosure.Completion; the
actual finite and continuous obligations stay inside those proofs. -/
namespace DiskCovering.N27.PhaseClosure.Goals
open Classification

abbrev first := PhaseParent.first
abbrev second := PhaseParent.second
abbrev third := PhaseParent.third
abbrev fourth := PhaseParent.fourth

/-- The four count equalities used by the phase geometry. -/
def InParent {R : ℝ} (C : ActualCompetitor R) (p : ParentDomain) : Prop :=
  C.owners.card = p.owners ∧ C.interfaceShell.card = p.shell ∧
  C.blockDeep.card = p.deep ∧ C.outsideBlock.card = p.auxiliary

theorem inParent_iff_counts {R : ℝ} (C : ActualCompetitor R) (p : ParentDomain) :
    InParent C p ↔ C.interfaceCounts = p := by
  cases p
  simp only [InParent, ActualCompetitor.interfaceCounts, ParentDomain.mk.injEq]

def Excluded (p : ParentDomain) : Prop :=
  ∀ (R : ℝ) (C : ActualCompetitor R), C.interfaceCounts = p → False

def allFour : Prop :=
  Excluded first ∧ Excluded second ∧ Excluded third ∧ Excluded fourth

/-- Shared physical-source keys keep original indices; `piece = none` is
an ordinary source, and a compound root requires every original closed leaf. -/
structure SourceKey where
  library : String
  sourceIndex : ℕ
  piece : Option ℕ
  deriving DecidableEq

end DiskCovering.N27.PhaseClosure.Goals
