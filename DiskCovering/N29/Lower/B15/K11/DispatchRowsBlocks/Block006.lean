module

public import DiskCovering.N29.Lower.B15.K11.DispatchLight
meta import DiskCovering.N29.Lower.B15.K11.DispatchLight

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch (rowOK)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
namespace RowsBlock006
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ j : Fin 15, rowOK ⟨576+j.val,by omega⟩=true := by native_decide
end RowsBlock006
end DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
