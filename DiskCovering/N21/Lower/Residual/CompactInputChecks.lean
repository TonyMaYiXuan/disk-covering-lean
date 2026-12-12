module

public import DiskCovering.N21.Lower.Residual.CompactInput
public import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N21.Lower.Residual.CompactInput
meta import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.CompactInput
open Exact.Certificate.CompactStream

/-- Format rejection is checked in Lean itself.  The external mutations
exercise the same contracts on every production table. -/
theorem rejects_malformed :
    parse ⟨1, r"00C1&0s-U50s-a8000mI000000I6"⟩ (fin 3) = none ∧
    parse ⟨1, r"0RdA(0RaF30RaI4000mH00000062"⟩ (fin 3) = none ∧
    parse ⟨2, r"00C1&0RaF40RaI4000pI00000093"⟩ rational = none ∧
    parse ⟨2, r"0RdA(0s#O50s-a8009sJ000000#L"⟩ rational = none ∧
    parse ⟨1, r"00C1&00001000000003100000000"⟩ positive = none ∧
    parse ⟨2, r"00C1&0^Ed70^NsC009sK000004Xd"⟩ (fixed 2 readNat) = none ∧
    parse ⟨4, r"00C1&0^Ed91Ox-G01@Ys000001flr/"⟩ (fixed 2 readNat) = none ∧
    parse ⟨3, r"00C1&0^Ed81Ox-G01@Ys000003rPV"⟩ (fixed 2 readNat) = none ∧
    parse ⟨5, r"00C1&0s#O80s-a800ANb000003,YW"⟩ (indexed 2 (fin 3)) = none ∧
    parse ⟨5, r"00C1&0s#O80s-a800ANb000005^La"⟩ (indexed 2 (fin 3)) = none ∧
    Exact.Certificate.CompactData.decode 1 "@0,1" = none ∧
    Exact.Certificate.CompactData.decode 1 "@1,1" = none ∧
    Exact.Certificate.CompactData.decode 1 "1 0" = none ∧
    Exact.Certificate.CompactData.decode 2 "1" = none := by native_decide

end DiskCovering.N21.Lower.Residual.CompactInput
