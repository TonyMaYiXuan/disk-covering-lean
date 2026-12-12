module

public import DiskCovering.N29.Lower.B15.K11.DispatchKernel
meta import DiskCovering.N29.Lower.B15.K11.DispatchKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch (markedOK)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
namespace MarkedBlock016
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ j : Fin 1, markedOK ⟨16+j.val,by omega⟩=true := by native_decide
end MarkedBlock016
end DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
