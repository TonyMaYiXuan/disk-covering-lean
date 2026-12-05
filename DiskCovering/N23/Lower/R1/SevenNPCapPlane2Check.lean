module

public import DiskCovering.N23.Lower.R1.SevenNPCapPlane2Data
meta import DiskCovering.N23.Lower.R1.SevenNPCapPlane2Data

@[expose] public section

namespace DiskCovering.N23.R1.SevenNPCapPlane2Check

theorem checked : SevenNPCapPlaneSource.check SevenNPCapPlane2Data.value=true := by native_decide

end DiskCovering.N23.R1.SevenNPCapPlane2Check
