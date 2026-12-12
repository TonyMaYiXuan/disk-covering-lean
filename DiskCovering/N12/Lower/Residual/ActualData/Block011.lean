module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_21014
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21014 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21014

namespace case_9_3_21016
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21016 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21016

namespace case_9_3_21017
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_21017 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_21017

namespace case_10_1_997
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_1_997 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_1_997

namespace case_10_1_1002
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_1_1002 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_1_1002

namespace case_10_1_1003
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_1_1003 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_1_1003

end DiskCovering.N12.Lower.Residual.ActualData.Actual
