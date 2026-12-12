module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_20984
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20984 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20984

namespace case_9_3_20985
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20985 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20985

namespace case_9_3_20986
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20986 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20986

namespace case_9_3_20987
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20987 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20987

namespace case_9_3_20988
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20988 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20988

end DiskCovering.N12.Lower.Residual.ActualData.Actual
