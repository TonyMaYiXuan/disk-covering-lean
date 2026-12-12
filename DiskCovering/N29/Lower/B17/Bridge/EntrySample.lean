module

public import DiskCovering.N29.Lower.B17.Bridge.Finite
meta import DiskCovering.N29.Lower.B17.Bridge.Finite

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells

def normalFee : ℤ := -16611713
theorem normal_entry : entry 1 false 18 74 normalFee 10=true := by native_decide

def clippedFee : ℤ := -18607473
theorem clipped_entry : entry 2 false 18 74 clippedFee 25=true := by native_decide

def parentFee : ℤ := -32835727
theorem parent_entry : entry 2 true 18 74 parentFee 15=true := by native_decide

end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells
