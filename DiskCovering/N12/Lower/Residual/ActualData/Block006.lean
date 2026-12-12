module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_20989
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20989 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20989

namespace case_9_3_20990
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20990 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20990

namespace case_9_3_20991
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20991 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20991

namespace case_9_3_20992
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20992 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20992

namespace case_9_3_20993
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20993 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20993

end DiskCovering.N12.Lower.Residual.ActualData.Actual
