module

public import DiskCovering.N29.Lower.Classification.AnnularPriceRun
meta import DiskCovering.N29.Lower.Classification.AnnularPriceRun

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice
open DiskCovering.N29.Lower.Classification.AnnularPrice
def outer : Price := ⟨(13/20),(187/20),(-633/250)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem outer_checked : run outer owners owners turns 32=true := by native_decide
theorem ordinary0 : singleRun (27/25) (38509/100000) ⟨0,22/7⟩ 22=true := by native_decide
theorem ordinary1 : singleRun (28/25) (35967/100000) ⟨0,22/7⟩ 22=true := by native_decide
theorem ordinary2 : singleRun (117/100) (411/1250) ⟨0,22/7⟩ 22=true := by native_decide
theorem joined0 : singleRun (173/200) (106481/200000) ⟨0,22/7⟩ 22=true := by native_decide
theorem joined1 : singleRun (177/200) (103591/200000) ⟨0,22/7⟩ 22=true := by native_decide
theorem joined2 : singleRun (91/100) (5001/10000) ⟨0,22/7⟩ 22=true := by native_decide
theorem pureOne : singleRun (13/40) (195737/200000) ⟨0,22/7⟩ 22=true := by native_decide
theorem pureHalf : singleRun (13/30) (1321/1500) ⟨0,22/7⟩ 22=true := by native_decide
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice
