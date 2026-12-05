module

public import DiskCovering.N21.Lower.Residual.CompactInput
meta import DiskCovering.N21.Lower.Residual.CompactInput

@[expose] public section

namespace DiskCovering.N21.Residual.CompactInput
open CompactData

/-- Format rejection is checked in Lean itself.  The external mutations
exercise the same contracts on every production table. -/
theorem rejects_malformed :
    parse ⟨1,"3"⟩ (fin 3) = none ∧
    parse ⟨1,"-1"⟩ (fin 3) = none ∧
    parse ⟨2,"1 0"⟩ rational = none ∧
    parse ⟨2,"1 -1"⟩ rational = none ∧
    parse ⟨1,"0"⟩ positive = none ∧
    parse ⟨2,"2 7"⟩ (fixed 2 readNat) = none ∧
    parse ⟨4,"2 7 8 9"⟩ (fixed 2 readNat) = none ∧
    parse ⟨3,"3 7 8"⟩ (fixed 2 readNat) = none ∧
    parse ⟨5,"2 1 1 0 2"⟩ (indexed 2 (fin 3)) = none ∧
    parse ⟨5,"2 0 1 1 3"⟩ (indexed 2 (fin 3)) = none ∧
    CompactData.decode 1 "@0,1" = none ∧
    CompactData.decode 1 "@1,1" = none ∧
    CompactData.decode 1 "1 0" = none ∧
    CompactData.decode 2 "1" = none := by native_decide

end DiskCovering.N21.Residual.CompactInput
