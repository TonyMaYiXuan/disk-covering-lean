module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_11_1_3460
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3460 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3460

namespace case_11_1_3461
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3461 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3461

namespace case_11_1_3462
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3462 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3462

namespace case_11_1_3463
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3463 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3463

end DiskCovering.N12.Lower.Residual.ActualData.Actual
