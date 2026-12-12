module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_11_1_2865
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_2865 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_2865

namespace case_11_1_2954
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_2954 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_2954

namespace case_11_1_3011
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3011 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3011

namespace case_11_1_3101
open Inputs.Actual (trigTable)
open Inputs.Actual.case_11_1_3101 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3101

end DiskCovering.N12.Lower.Residual.ActualData.Actual
