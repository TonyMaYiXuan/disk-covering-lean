module

public import DiskCovering.N23.Lower.R1.SevenNPCapPlane3Data
meta import DiskCovering.N23.Lower.R1.SevenNPCapPlane3Data

@[expose] public section

namespace DiskCovering.N23.R1.SevenNPCapPlane3Check

theorem checked : SevenNPCapPlaneSource.check SevenNPCapPlane3Data.value=true := by native_decide

end DiskCovering.N23.R1.SevenNPCapPlane3Check
