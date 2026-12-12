module

public import DiskCovering.N30.Lower.B16.OneDeep.Checks
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B16.OneDeep.Checks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

namespace Block012

def code : Exact.Certificate.CompactStream.Payload := ⟨17, r"1p!k,00,z14h-hWG7k;A0]_BbM*si/wptSTTKP$!fE^R_Eo?IK00L"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def span0 : Span := ⟨1264,1364⟩
def proposal0 := block.rows[0]?.getD default
def near0 := proposal0.inner[0]?.getD ⟨0,false,0,0,0⟩
def result0 : Profile where
  span := span0
  inner := tree span0 near0
  sound := tree_sound _ _
  valid := by native_decide
  rate := 66782844
  free := 14679270
  one := 15901738
  two := 16680187
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span1 : Span := ⟨1364,1380⟩
def proposal1 := block.rows[1]?.getD default
def near1 := proposal1.inner[0]?.getD ⟨0,false,0,0,0⟩
def result1 : Profile where
  span := span1
  inner := tree span1 near1
  sound := tree_sound _ _
  valid := by native_decide
  rate := 66306437
  free := 14574553
  one := 15810774
  two := 16534108
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide
end Block012

end DiskCovering.N30.Lower.B16.OneDeep
