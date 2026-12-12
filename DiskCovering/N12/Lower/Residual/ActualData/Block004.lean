module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_20979
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20979 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20979

namespace case_9_3_20980
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20980 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20980

namespace case_9_3_20981
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20981 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20981

namespace case_9_3_20982
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20982 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20982

namespace case_9_3_20983
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20983 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20983

end DiskCovering.N12.Lower.Residual.ActualData.Actual
