module

public import DiskCovering.N29.Lower.B16.Leaf.FineGrid
meta import DiskCovering.N29.Lower.B16.Leaf.FineGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Classification.SixteenLeaf.Surgery.Fine
open DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine (Bin check)
set_option maxRecDepth 1000000 in
theorem block001 : ∀ (jump : Bool) (j : Bin),
    check jump ⟨1, by decide⟩ j = true := by native_decide
end DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Classification.SixteenLeaf.Surgery.Fine
