module

public import DiskCovering.N29.Lower.B15.AngularThree
meta import DiskCovering.N29.Lower.B15.AngularThree

@[expose] public section

namespace DiskCovering.N29.Lower.B15.AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block013
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three (correct)
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem checked : ∀ i : Fin 48, correct ⟨1248+i.val,by omega⟩=true := by native_decide
end DiskCovering.N29.Lower.B15.AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block013
