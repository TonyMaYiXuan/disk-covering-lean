module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9771
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9771 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9771

namespace case_10_2_9780
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9780 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9780

namespace case_10_2_9781
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9781 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9781

namespace case_10_2_9783
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9783 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9783

namespace case_10_2_9786
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9786 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9786

end DiskCovering.N12.Lower.Residual.ActualData.Actual
