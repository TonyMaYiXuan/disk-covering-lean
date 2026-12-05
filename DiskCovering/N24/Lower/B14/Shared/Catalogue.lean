module

public import DiskCovering.N24.Lower.B14.Shared.Block000
meta import DiskCovering.N24.Lower.B14.Shared.Block000

@[expose] public section

namespace DiskCovering.N24.B14.Shared
open SharedPacket
def blocks : List {rs : List Row // rs.all Row.check=true} := [
  Block000.block,
  Block001.block,
  Block002.block,
  Block003.block,
  Block004.block,
  Block005.block]
def table := IndexedBlocks.ofCheckedLists Row.check blocks
theorem complete : ∀ a b : Fin 11, ∀ c : Fin 14,a≤b → atKey table.val a b c=true := by native_decide
theorem row (a b : Fin 11) (c : Fin 14) (h : a≤b) :
    ∃ r : Row,r.check=true ∧ r.a=a.val ∧ r.b=b.val ∧ r.c=c.val :=
  lookup table.property (complete a b c h)
end DiskCovering.N24.B14.Shared
