module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_21004
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21004 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21004

namespace case_9_3_21005
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21005 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21005

namespace case_9_3_21006
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21006 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21006

namespace case_9_3_21007
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21007 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21007

namespace case_9_3_21008
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21008 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21008

end DiskCovering.N12.Lower.Residual.ActualData.Actual
