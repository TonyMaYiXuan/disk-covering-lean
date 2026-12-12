module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9761
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9761 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9761

namespace case_10_2_9762
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9762 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9762

namespace case_10_2_9763
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9763 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9763

namespace case_10_2_9769
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9769 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9769

namespace case_10_2_9770
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9770 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9770

end DiskCovering.N12.Lower.Residual.ActualData.Actual
