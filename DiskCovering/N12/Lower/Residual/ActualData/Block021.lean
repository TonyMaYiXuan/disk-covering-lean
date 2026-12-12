module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9875
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9875 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9875

end DiskCovering.N12.Lower.Residual.ActualData.Actual
