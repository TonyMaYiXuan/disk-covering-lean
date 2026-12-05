module

public import DiskCovering.N23.Lower.R1.SevenNPCapPlane0Data
meta import DiskCovering.N23.Lower.R1.SevenNPCapPlane0Data

@[expose] public section

namespace DiskCovering.N23.R1.SevenNPCapPlane0Check

theorem checked : SevenNPCapPlaneSource.check SevenNPCapPlane0Data.value=true := by native_decide

end DiskCovering.N23.R1.SevenNPCapPlane0Check
