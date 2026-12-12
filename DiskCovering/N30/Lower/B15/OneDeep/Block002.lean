module

public import DiskCovering.N30.Lower.B15.OneDeep.Probe
meta import DiskCovering.N30.Lower.B15.OneDeep.Probe
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.OneDeep.Block002
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

def code : Exact.Certificate.CompactStream.Payload := ⟨27, r"0RdA(0^EdW4,E@pQbjTm00RI,OYx5YI(Mk(-!Gpog/Lq;2nJAyA8FMEWC51T04(Q"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def interval0 : Span := ⟨1400,1800⟩
def proposal0 : Proposal := block.rows[0]?.getD default
def near0 := (proposal0.inner[0]?).getD ⟨0,false,0,0,0⟩
def far0 := (proposal0.boundary[0]?).getD ⟨0,false,0,0,0⟩
def profile0 : Profile where
  span := interval0
  inner := tree interval0 near0
  outer := tree interval0 far0
  cap := 682601
  inner_sound := tree_sound _ _
  outer_sound := tree_sound _ _
  inner_valid := by native_decide
  outer_valid := by native_decide
  priced := by native_decide
  total := by native_decide

def interval1 : Span := ⟨1800,2300⟩
def proposal1 : Proposal := block.rows[1]?.getD default
def near1 := (proposal1.inner[0]?).getD ⟨0,false,0,0,0⟩
def far1 := (proposal1.boundary[0]?).getD ⟨0,false,0,0,0⟩
def profile1 : Profile where
  span := interval1
  inner := tree interval1 near1
  outer := tree interval1 far1
  cap := 682599
  inner_sound := tree_sound _ _
  outer_sound := tree_sound _ _
  inner_valid := by native_decide
  outer_valid := by native_decide
  priced := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.B15.OneDeep.Block002
