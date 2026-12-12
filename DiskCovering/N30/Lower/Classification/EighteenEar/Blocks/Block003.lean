module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Tangent
meta import DiskCovering.N30.Lower.Classification.EighteenEar.Tangent

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar.Blocks.Rows

def line30 : Line := ⟨1,2,(1212129/2000000),(907613/1000000)⟩
theorem valid30 : test line30 12 0 0.219806=true := by native_decide

def line31 : Line := ⟨1,1,(8809199/10000000),(2534627/5000000)⟩
theorem valid31 : test line31 13 0 0.219806=true := by native_decide

def line32 : Line := ⟨1,(3/2),(14352143/10000000),(7957841/10000000)⟩
theorem valid32 : test line32 13 0 0.219806=true := by native_decide

end DiskCovering.N30.Lower.Classification.EighteenEar.Blocks.Rows
