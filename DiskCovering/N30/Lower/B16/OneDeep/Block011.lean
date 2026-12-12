module

public import DiskCovering.N30.Lower.B16.OneDeep.Checks
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B16.OneDeep.Checks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

namespace Block011

def code : Exact.Certificate.CompactStream.Payload := ⟨25, r"1p!k,00,z94h-hWG7k;A0]_EMX8,?LTP+D[jVPSZAO~T2eVT/7:nH&40SQ-v"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def span0 : Span := ⟨984,1064⟩
def proposal0 := block.rows[0]?.getD default
def near0 := proposal0.inner[0]?.getD ⟨0,false,0,0,0⟩
def result0 : Profile where
  span := span0
  inner := tree span0 near0
  sound := tree_sound _ _
  valid := by native_decide
  rate := 69164882
  free := 15202857
  one := 16283837
  two := 17522375
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span1 : Span := ⟨1064,1164⟩
def proposal1 := block.rows[1]?.getD default
def near1 := proposal1.inner[0]?.getD ⟨0,false,0,0,0⟩
def result1 : Profile where
  span := span1
  inner := tree span1 near1
  sound := tree_sound _ _
  valid := by native_decide
  rate := 68425629
  free := 15040364
  one := 16215405
  two := 17337773
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span2 : Span := ⟨1164,1264⟩
def proposal2 := block.rows[2]?.getD default
def near2 := proposal2.inner[0]?.getD ⟨0,false,0,0,0⟩
def result2 : Profile where
  span := span2
  inner := tree span2 near2
  sound := tree_sound _ _
  valid := by native_decide
  rate := 67604237
  free := 14859817
  one := 16058572
  two := 16957613
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide
end Block011

end DiskCovering.N30.Lower.B16.OneDeep
