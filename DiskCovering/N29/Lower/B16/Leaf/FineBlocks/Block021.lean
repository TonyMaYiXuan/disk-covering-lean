module

public import DiskCovering.N29.Lower.B16.Leaf.FineGrid
meta import DiskCovering.N29.Lower.B16.Leaf.FineGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Classification.SixteenLeaf.Surgery.Fine
open DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine (Bin check)
set_option maxRecDepth 1000000 in
theorem block021 : ∀ (jump : Bool) (k : Fin 8) (j : Bin),
    check jump ⟨184 + k.val, by omega⟩ j = true := by native_decide
end DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Classification.SixteenLeaf.Surgery.Fine
