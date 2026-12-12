module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9637
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9637 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9637

namespace case_10_2_9640
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9640 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9640

namespace case_10_2_9653
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9653 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9653

namespace case_10_2_9654
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9654 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9654

namespace case_10_2_9655
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9655 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9655

end DiskCovering.N12.Lower.Residual.ActualData.Actual
