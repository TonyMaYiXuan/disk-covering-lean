module

public import DiskCovering.N30.Lower.B16.OneDeep.Checks
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B16.OneDeep.Checks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

namespace Block005

def code : Exact.Certificate.CompactStream.Payload := ⟨25, r"1p!k,00,z92;zrMLJtiL1OqfQ:i@=)]CW~GrLj7KaR5CG2fvHRM_?5i00J"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def span0 : Span := ⟨176,198⟩
def proposal0 := block.rows[0]?.getD default
def near0 := proposal0.inner[0]?.getD ⟨0,false,0,0,0⟩
def result0 : Profile where
  span := span0
  inner := tree span0 near0
  sound := tree_sound _ _
  valid := by native_decide
  rate := 76039935
  free := 16714034
  one := 16754781
  two := 18776888
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span1 : Span := ⟨198,220⟩
def proposal1 := block.rows[1]?.getD default
def near1 := proposal1.inner[0]?.getD ⟨0,false,0,0,0⟩
def result1 : Profile where
  span := span1
  inner := tree span1 near1
  sound := tree_sound _ _
  valid := by native_decide
  rate := 75859229
  free := 16674314
  one := 16722399
  two := 18747247
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span2 : Span := ⟨220,242⟩
def proposal2 := block.rows[2]?.getD default
def near2 := proposal2.inner[0]?.getD ⟨0,false,0,0,0⟩
def result2 : Profile where
  span := span2
  inner := tree span2 near2
  sound := tree_sound _ _
  valid := by native_decide
  rate := 75678523
  free := 16634594
  one := 16691098
  two := 18717427
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide
end Block005

end DiskCovering.N30.Lower.B16.OneDeep
