module

public import DiskCovering.N27.Lower.B17.Area17.BalancedPart00
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart00
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart01
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart01
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart02
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart02
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart03
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart03
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart04
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart04
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart05
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart05
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart06
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart06
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart07
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart07
public import DiskCovering.N27.Lower.B17.Area17.BalancedPart08
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart08

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedAll

open PhaseClosure

def cases := Balanced.collectCases [BalancedPart00.cases, BalancedPart01.cases, BalancedPart02.cases, BalancedPart03.cases, BalancedPart04.cases, BalancedPart05.cases, BalancedPart06.cases, BalancedPart07.cases, BalancedPart08.cases]

private theorem all_cores : cases.val=List.finRange 2002 := by native_decide

theorem excluded {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (h : Goals.InParent C Goals.fourth) (hw : P.word=Star.word) : False := Balanced.actual cases all_cores P h hw

end DiskCovering.N27.Classification.Area17.BalancedAll
