module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9617
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9617 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9617

namespace case_10_2_9619
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9619 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9619

namespace case_10_2_9620
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9620 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9620

namespace case_10_2_9622
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9622 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9622

namespace case_10_2_9623
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9623 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9623

end DiskCovering.N12.Lower.Residual.ActualData.Actual
