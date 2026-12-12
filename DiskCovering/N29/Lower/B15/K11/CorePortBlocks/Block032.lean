module

public import DiskCovering.N29.Lower.B15.K11.CorePort
meta import DiskCovering.N29.Lower.B15.K11.CorePort

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block032
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort (rowCount valid)
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem checked : ∀ j : Fin 48,valid ⟨1536+j.val,by unfold rowCount; omega⟩=true := by native_decide
end DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block032
