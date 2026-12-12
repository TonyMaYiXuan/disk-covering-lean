module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_9_2_2544
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_2_2544 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_2_2544

namespace case_9_2_2545
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_2_2545 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_2_2545

namespace case_9_2_2546
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_2_2546 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_2_2546

namespace case_9_2_2547
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_2_2547 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_2_2547

namespace case_9_3_20967
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20967 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20967

namespace case_9_3_20968
open Inputs.Actual (trigTable)
open Inputs.Actual.case_9_3_20968 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_9_3_20968

end DiskCovering.N12.Lower.Residual.ActualData.Actual
