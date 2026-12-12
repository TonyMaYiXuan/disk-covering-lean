module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_20999
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20999 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20999

namespace case_9_3_21000
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21000 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21000

namespace case_9_3_21001
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21001 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21001

namespace case_9_3_21002
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21002 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21002

namespace case_9_3_21003
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21003 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21003

end DiskCovering.N12.Lower.Residual.ActualData.Actual
