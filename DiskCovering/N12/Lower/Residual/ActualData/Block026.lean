module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_11_1_3456
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3456 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3456

namespace case_11_1_3457
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3457 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3457

namespace case_11_1_3458
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3458 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3458

namespace case_11_1_3459
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3459 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3459

end DiskCovering.N12.Lower.Residual.ActualData.Actual
