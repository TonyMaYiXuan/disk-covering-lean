module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_11_1_328
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_328 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_328

namespace case_11_1_966
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_966 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_966

namespace case_11_1_1208
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_1208 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_1208

namespace case_11_1_1533
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_1533 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_1533

namespace case_11_1_2168
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_2168 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_2168

end DiskCovering.N12.Lower.Residual.ActualData.Actual
