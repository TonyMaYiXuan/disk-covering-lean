module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_11_1_3216
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3216 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3216

namespace case_11_1_3383
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3383 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3383

namespace case_11_1_3454
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3454 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3454

namespace case_11_1_3455
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3455 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3455

end DiskCovering.N12.Lower.Residual.ActualData.Actual
