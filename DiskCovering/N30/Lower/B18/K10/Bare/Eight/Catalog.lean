module

public import DiskCovering.N30.Lower.B18.K10.Bare.Eight.NetworkBank

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Eight.B18Actual.TenBareEight

def book:=Exact.Certificate.IndexedBlocks.ofCheckedLists (Planar.Phases.B18Actual.PhaseSites.approved sampling.val grid) [good0]
def select : Nat→Nat
  | 0=>0
  | 2=>1
  | 3=>2
  | 4=>3
  | 6=>4
  | 7=>5
  | 8=>6
  | 9=>7
  | _=>book.val.size

end DiskCovering.N30.Lower.B18.K10.Bare.Eight.B18Actual.TenBareEight
