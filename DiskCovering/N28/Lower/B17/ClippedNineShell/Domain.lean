module

public import DiskCovering.N28.Lower.B17.ClippedNineShell

@[expose] public section

namespace DiskCovering.N28.Lower.B17.ClippedNineShell.Domain
open DiskCovering.N28.Lower.Energy.Area.Network
def sourceKeys := keyGroups.flatten.mergeSort (fun a b => decide (a≤b))
theorem at_source (k : Nat) (h : k∈sourceKeys) :
    ∃ b∈blocks, ∃ r∈b.2.rows,r.key=k ∧ (∀ z:Site→Point,¬(∀ q∈r.charges,q.Physical z)) :=
  at_key k (by simpa [sourceKeys] using h)
end DiskCovering.N28.Lower.B17.ClippedNineShell.Domain
