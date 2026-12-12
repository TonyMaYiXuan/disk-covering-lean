module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9624
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9624 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9624

namespace case_10_2_9628
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9628 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9628

namespace case_10_2_9629
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9629 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9629

namespace case_10_2_9630
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9630 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9630

namespace case_10_2_9636
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9636 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9636

end DiskCovering.N12.Lower.Residual.ActualData.Actual
