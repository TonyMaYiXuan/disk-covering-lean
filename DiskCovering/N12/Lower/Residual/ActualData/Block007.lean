module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_3_20994
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20994 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20994

namespace case_9_3_20995
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20995 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20995

namespace case_9_3_20996
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20996 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20996

namespace case_9_3_20997
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20997 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20997

namespace case_9_3_20998
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20998 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20998

end DiskCovering.N12.Lower.Residual.ActualData.Actual
