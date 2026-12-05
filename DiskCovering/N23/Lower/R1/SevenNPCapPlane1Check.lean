module

public import DiskCovering.N23.Lower.R1.SevenNPCapPlane1Data
meta import DiskCovering.N23.Lower.R1.SevenNPCapPlane1Data

@[expose] public section

namespace DiskCovering.N23.R1.SevenNPCapPlane1Check

theorem checked : SevenNPCapPlaneSource.check SevenNPCapPlane1Data.value=true := by native_decide

end DiskCovering.N23.R1.SevenNPCapPlane1Check
