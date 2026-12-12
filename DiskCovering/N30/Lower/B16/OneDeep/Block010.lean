module

public import DiskCovering.N30.Lower.B16.OneDeep.Checks
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B16.OneDeep.Checks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

namespace Block010

def code : Exact.Certificate.CompactStream.Payload := ⟨25, r"1p!k,00,z94GaSUG7k;91OzigV*mgHzby%Am&Q4uAP1qk49)b3U336=08leT"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def span0 : Span := ⟨744,824⟩
def proposal0 := block.rows[0]?.getD default
def near0 := proposal0.inner[0]?.getD ⟨0,false,0,0,0⟩
def result0 : Profile where
  span := span0
  inner := tree span0 near0
  sound := tree_sound _ _
  valid := by native_decide
  rate := 71136223
  free := 15636169
  one := 16208572
  two := 17917142
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span1 : Span := ⟨824,904⟩
def proposal1 := block.rows[1]?.getD default
def near1 := proposal1.inner[0]?.getD ⟨0,false,0,0,0⟩
def result1 : Profile where
  span := span1
  inner := tree span1 near1
  sound := tree_sound _ _
  valid := by native_decide
  rate := 70479110
  free := 15491732
  one := 16228029
  two := 17786492
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span2 : Span := ⟨904,984⟩
def proposal2 := block.rows[2]?.getD default
def near2 := proposal2.inner[0]?.getD ⟨0,false,0,0,0⟩
def result2 : Profile where
  span := span2
  inner := tree span2 near2
  sound := tree_sound _ _
  valid := by native_decide
  rate := 69821996
  free := 15347294
  one := 16252970
  two := 17654927
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide
end Block010

end DiskCovering.N30.Lower.B16.OneDeep
