module

public import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid
meta import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Classification.SixteenSingleEar.Matrix
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix (Bin test)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem block6 : ∀ (b : Bool) (k : Fin 18) (j : Bin),
    test b ⟨108 + k.val, by omega⟩ j = true := by native_decide
end DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Classification.SixteenSingleEar.Matrix
