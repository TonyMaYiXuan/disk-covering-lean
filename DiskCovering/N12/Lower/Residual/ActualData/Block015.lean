module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9656
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9656 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9656

namespace case_10_2_9662
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9662 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9662

namespace case_10_2_9755
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9755 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9755

namespace case_10_2_9757
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9757 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9757

namespace case_10_2_9758
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9758 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9758

end DiskCovering.N12.Lower.Residual.ActualData.Actual
