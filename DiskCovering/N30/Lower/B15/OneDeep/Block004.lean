module

public import DiskCovering.N30.Lower.B15.OneDeep.Probe
meta import DiskCovering.N30.Lower.B15.OneDeep.Probe
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.OneDeep.Block004
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨14, r"0RdA(3jzQR5f2RvG&CX+00003p)aZc9hkZ[lcIS(ip=(e00"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def interval0 : Span := ⟨3100,3400⟩
def proposal0 : Proposal := block.rows[0]?.getD default
def near0 := (proposal0.inner[0]?).getD ⟨0,false,0,0,0⟩
def far0 := (proposal0.boundary[0]?).getD ⟨0,false,0,0,0⟩
def profile0 : Profile where
  span := interval0
  inner := tree interval0 near0
  outer := tree interval0 far0
  cap := 682600
  inner_sound := tree_sound _ _
  outer_sound := tree_sound _ _
  inner_valid := by native_decide
  outer_valid := by native_decide
  priced := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.B15.OneDeep.Block004
