module

public import DiskCovering.N29.Lower.B17.K10.DeepRimGeometry
meta import DiskCovering.N29.Lower.B17.K10.DeepRimGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenNet
open B17.K10.Classification.SeventeenTen.DeepRim
def rate : ℚ := 109/10
def fee : ℚ := 25578379/10000000
def target : ℚ := 137/5
theorem checked : chords rate fee false ⟨0,1⟩ 12=true := by native_decide
end DiskCovering.N29.Lower.B16.Classification.SixteenNet
