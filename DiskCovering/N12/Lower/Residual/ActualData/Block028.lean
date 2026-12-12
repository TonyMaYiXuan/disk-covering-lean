module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_11_1_3464
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3464 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3464

namespace case_11_1_3465
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3465 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3465

namespace case_11_1_3466
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3466 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3466

namespace case_11_1_3467
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3467 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3467

end DiskCovering.N12.Lower.Residual.ActualData.Actual
