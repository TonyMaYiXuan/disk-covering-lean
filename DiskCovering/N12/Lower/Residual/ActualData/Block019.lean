module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Lower.Residual.ActualData.Actual
open Inputs.Actual (trigTable)

namespace case_10_2_9798
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9798 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9798

namespace case_10_2_9799
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9799 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9799

namespace case_10_2_9867
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9867 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9867

namespace case_10_2_9871
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9871 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9871

namespace case_10_2_9872
open Inputs.Actual (trigTable)
open Inputs.Actual.case_10_2_9872 (certificate)
theorem checked : certificate.check trigTable = true := by native_decide
end case_10_2_9872

end DiskCovering.N12.Lower.Residual.ActualData.Actual
