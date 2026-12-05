module

public import DiskCovering.N12.Lower.Residual.ActualData.Inputs
meta import DiskCovering.N12.Lower.Residual.ActualData.Inputs

@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace DiskCovering.N12.Residual.Actual

namespace case_11_1_3128
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3128

namespace case_11_1_3161
theorem checked : certificate.check trigTable = true := by native_decide
end case_11_1_3161

end DiskCovering.N12.Residual.Actual
