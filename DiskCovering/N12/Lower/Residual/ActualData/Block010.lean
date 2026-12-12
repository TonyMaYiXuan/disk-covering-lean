module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_21009
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21009 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21009

namespace case_9_3_21010
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21010 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21010

namespace case_9_3_21011
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21011 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21011

namespace case_9_3_21012
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21012 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21012

namespace case_9_3_21013
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21013 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21013

end DiskCovering.N12.Lower.Residual.ActualData.Actual
