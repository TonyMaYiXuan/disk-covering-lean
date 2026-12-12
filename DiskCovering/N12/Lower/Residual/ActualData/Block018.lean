module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9789
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9789 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9789

namespace case_10_2_9792
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9792 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9792

namespace case_10_2_9794
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9794 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9794

namespace case_10_2_9796
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9796 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9796

namespace case_10_2_9797
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9797 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9797

end DiskCovering.N12.Lower.Residual.ActualData.Actual
