module

public import DiskCovering.N29.Lower.B16.Leaf.FineGrid
meta import DiskCovering.N29.Lower.B16.Leaf.FineGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Classification.SixteenLeaf.Surgery.Fine
open DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine (Bin check)
set_option maxRecDepth 1000000 in
theorem block025 : ∀ (jump : Bool) (k : Fin 16) (j : Bin),
    check jump ⟨224 + k.val, by omega⟩ j = true := by native_decide
end DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Classification.SixteenLeaf.Surgery.Fine
