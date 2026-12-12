module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_20969
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20969 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20969

namespace case_9_3_20970
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20970 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20970

namespace case_9_3_20971
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20971 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20971

namespace case_9_3_20972
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20972 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20972

namespace case_9_3_20973
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20973 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20973

end DiskCovering.N12.Lower.Residual.ActualData.Actual
