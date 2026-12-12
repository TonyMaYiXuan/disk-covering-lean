module

public import DiskCovering.N29.Lower.B16.K11.PriceCheck
meta import DiskCovering.N29.Lower.B16.K11.PriceCheck

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.CoreMeshBlocks.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.Block001
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh (Role ok role)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem paid : ∀ j : Role,32 ≤ j.val → j.val < 50 → ok (role j) = true := by native_decide

end DiskCovering.N29.Lower.B16.K11.CoreMeshBlocks.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.Block001
