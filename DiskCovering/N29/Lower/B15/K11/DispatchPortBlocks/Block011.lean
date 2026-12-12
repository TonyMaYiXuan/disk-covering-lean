module

public import DiskCovering.N29.Lower.B15.K11.DispatchPort
meta import DiskCovering.N29.Lower.B15.K11.DispatchPort

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.DispatchPortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch (portOK)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
namespace PortBlock011
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ j : Fin 96, portOK ⟨1056+j.val,by omega⟩=true := by native_decide
end PortBlock011
end DiskCovering.N29.Lower.B15.K11.DispatchPortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
