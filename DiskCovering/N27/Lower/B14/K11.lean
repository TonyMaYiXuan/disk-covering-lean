module

public import DiskCovering.N27.Lower.B14.RingArea.ActualRing

@[expose] public section

namespace DiskCovering.N27.Lower.B14.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (actualBoundary actualBoundary_size blockDeep interfaceShell outsideBlock owners)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

/-- Attachments are already absent on this integer parent. All eleven-shell
words enter the same physical area bound, including chorded realizations. -/
theorem fourteen_eleven_twoDeep_excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=14) (hk : C.interfaceShell.card=11) (_hd : C.blockDeep.card=2)
    (ha : C.outsideBlock.card=0) : False :=
  RingArea.Classification.Area14.excluded C C.actualBoundary hB ha (Or.inr (Or.inl (C.actualBoundary_size.trans hk)))

end DiskCovering.N27.Lower.B14.Classification.ActualCompetitor
