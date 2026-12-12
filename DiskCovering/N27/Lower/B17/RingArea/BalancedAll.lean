module

public import DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Group01
meta import DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Group01

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedAll
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open Residual.PhaseClosure Posterior.Product.PhaseClosure

def cases := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.collectCases [DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart00.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart01.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart02.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart03.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart04.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart05.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart06.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart07.cases, DiskCovering.N27.Lower.B17.RingArea.BalancedGroups.Classification.Area17.BalancedPart08.cases]

private theorem all_cores : cases.val=List.finRange 2002 := by native_decide

theorem excluded {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.fourth) (hw : P.word=DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.word) : False := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.actual cases all_cores P h hw

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedAll
