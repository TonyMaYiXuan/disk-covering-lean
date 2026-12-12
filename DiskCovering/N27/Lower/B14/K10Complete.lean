module

public import DiskCovering.N27.Lower.B14.RingArea.ActualRing
public import DiskCovering.N27.Lower.B14.OwnerArea.NoOutside

@[expose] public section

/-! Elimination of any 14-owner, 10-shell actual competitor by proving empty
outside block and applying the B14 ring-area exclusion directly. -/
namespace DiskCovering.N27.Lower.B14.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

namespace ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (actualBoundary actualBoundary_size interfaceShell owners)
variable {R : ℝ} (C : ActualCompetitor R)

theorem fourteen_ten_excluded (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 10) : False :=
  RingArea.Classification.Area14.excluded C C.actualBoundary hB
    (Lower.B14.OwnerArea.NoOutside.fourteen_no_outside C hB)
    (Or.inl (C.actualBoundary_size.trans hk))

end ActualCompetitor

end DiskCovering.N27.Lower.B14.Classification
