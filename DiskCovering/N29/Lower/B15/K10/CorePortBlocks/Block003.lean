module

public import DiskCovering.N29.Lower.B15.K10.CorePort
meta import DiskCovering.N29.Lower.B15.K10.CorePort

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Block003
open DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained (valid)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ j : Fin 40, valid ⟨120+j.val,by omega⟩ = true := by native_decide
end DiskCovering.N29.Lower.B15.K10.CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Block003
