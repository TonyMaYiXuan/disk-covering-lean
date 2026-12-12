module

public import DiskCovering.N30.Lower.B18.Tail.PriceBank.Block000
public import DiskCovering.N30.Lower.B18.Tail.PriceBank.Block001
public import DiskCovering.N30.Lower.B18.Tail.PriceBank.Block002
meta import DiskCovering.N30.Lower.B18.Tail.Rows
meta import DiskCovering.N30.Lower.B18.Tail.PriceBank.Block000
meta import DiskCovering.N30.Lower.B18.Tail.PriceBank.Block001
meta import DiskCovering.N30.Lower.B18.Tail.PriceBank.Block002

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Tail.B18Actual.TailBank
open PriceBank.B18Actual.TailBank (block0 block1 block2)

open DiskCovering.N30.Lower.B18.Tail.B18Actual.TailRows

def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checked [block0, block1, block2]

theorem size : table.val.size=1122:=by native_decide
def entry (i : Fin 1122) := table.val.get (i.cast size.symm)
theorem position : ∀i : Fin 1122,(entry i).original=i.val := by native_decide
theorem valid (i : Fin 1122) : Caps.B18Actual.CapRodPrice.accepts (entry i).weights=true ∧
    Caps.B18Actual.CapRodPrice.supports (entry i).weights (faces i.val)=true := by
  have c:=table.property (i.cast size.symm)
  change checked (entry i)=true at c
  unfold checked at c
  rw [position] at c
  exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c).1).2,(Bool.and_eq_true_iff.mp c).2⟩

end DiskCovering.N30.Lower.B18.Tail.B18Actual.TailBank
