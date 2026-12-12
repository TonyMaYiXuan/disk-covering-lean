module

public import DiskCovering.N30.Lower.B16.OneDeep.Checks
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B16.OneDeep.Checks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

namespace Block006

def code : Exact.Certificate.CompactStream.Payload := ⟨25, r"1p!k,00,z93JC)OLJtoO1OOy7:i@=)emx0Mfs&0uaR5CF4^oQKXR[c&00Y"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def span0 : Span := ⟨242,264⟩
def proposal0 := block.rows[0]?.getD default
def near0 := proposal0.inner[0]?.getD ⟨0,false,0,0,0⟩
def result0 : Profile where
  span := span0
  inner := tree span0 near0
  sound := tree_sound _ _
  valid := by native_decide
  rate := 75497816
  free := 16594873
  one := 16660783
  two := 18687443
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span1 : Span := ⟨264,294⟩
def proposal1 := block.rows[1]?.getD default
def near1 := proposal1.inner[0]?.getD ⟨0,false,0,0,0⟩
def result1 : Profile where
  span := span1
  inner := tree span1 near1
  sound := tree_sound _ _
  valid := by native_decide
  rate := 75284254
  free := 16547931
  one := 16600806
  two := 18656031
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span2 : Span := ⟨294,324⟩
def proposal2 := block.rows[2]?.getD default
def near2 := proposal2.inner[0]?.getD ⟨0,false,0,0,0⟩
def result2 : Profile where
  span := span2
  inner := tree span2 near2
  sound := tree_sound _ _
  valid := by native_decide
  rate := 75037837
  free := 16493767
  one := 16562455
  two := 18614645
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide
end Block006

end DiskCovering.N30.Lower.B16.OneDeep
