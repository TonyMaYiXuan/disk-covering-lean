module

public import DiskCovering.N30.Lower.B16.OneDeep.Checks
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N30.Lower.B16.OneDeep.Checks
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached

namespace Block009

def code : Exact.Certificate.CompactStream.Payload := ⟨25, r"1p!k,00,z93/0DSG7k.71Or1vV*mgHep(WFF0eB_AP1rRnhkpC;MeVW0q2k"⟩
attribute [irreducible] code

def block : DataBlock where
  code := code
  rows := (decode code).getD []
  rows_eq := rfl
  valid := by native_decide

def span0 : Span := ⟨564,624⟩
def proposal0 := block.rows[0]?.getD default
def near0 := proposal0.inner[0]?.getD ⟨0,false,0,0,0⟩
def result0 : Profile where
  span := span0
  inner := tree span0 near0
  sound := tree_sound _ _
  valid := by native_decide
  rate := 72696869
  free := 15979208
  one := 16231113
  two := 18215979
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span1 : Span := ⟨624,684⟩
def proposal1 := block.rows[1]?.getD default
def near1 := proposal1.inner[0]?.getD ⟨0,false,0,0,0⟩
def result1 : Profile where
  span := span1
  inner := tree span1 near1
  sound := tree_sound _ _
  valid := by native_decide
  rate := 72204033
  free := 15870880
  one := 16239318
  two := 18119055
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide

def span2 : Span := ⟨684,744⟩
def proposal2 := block.rows[2]?.getD default
def near2 := proposal2.inner[0]?.getD ⟨0,false,0,0,0⟩
def result2 : Profile where
  span := span2
  inner := tree span2 near2
  sound := tree_sound _ _
  valid := by native_decide
  rate := 71711198
  free := 15762552
  one := 16249633
  two := 18021780
  cut0 := by native_decide
  cut1 := by native_decide
  cut2 := by native_decide
  total := by native_decide
end Block009

end DiskCovering.N30.Lower.B16.OneDeep
