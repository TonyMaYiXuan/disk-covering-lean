module

public import DiskCovering.N29.Lower.B15.K11.DispatchChains
meta import DiskCovering.N29.Lower.B15.K11.DispatchChains

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch (coreOK)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
namespace CoreBlock011
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ j : Fin 96, coreOK ⟨1056+j.val,by omega⟩=true := by native_decide
end CoreBlock011
end DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
