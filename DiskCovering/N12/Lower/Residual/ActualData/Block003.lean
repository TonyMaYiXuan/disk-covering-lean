module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_20974
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20974 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20974

namespace case_9_3_20975
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20975 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20975

namespace case_9_3_20976
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20976 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20976

namespace case_9_3_20977
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20977 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20977

namespace case_9_3_20978
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20978 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20978

end DiskCovering.N12.Lower.Residual.ActualData.Actual
