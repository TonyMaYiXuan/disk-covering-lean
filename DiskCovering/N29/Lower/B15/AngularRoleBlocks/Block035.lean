module

public import DiskCovering.N29.Lower.B15.AngularRole
meta import DiskCovering.N29.Lower.B15.AngularRole

@[expose] public section

namespace DiskCovering.N29.Lower.B15.AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block035
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular (valid)
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem checked : ∀ i : Fin 48, valid ⟨1680+i.val,by omega⟩ = true := by native_decide
end DiskCovering.N29.Lower.B15.AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block035
