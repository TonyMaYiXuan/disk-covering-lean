module

public import DiskCovering.N29.Lower.B16.Leaf.MarketGrid
meta import DiskCovering.N29.Lower.B16.Leaf.MarketGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Classification.SixteenLeaf.Surgery.Market
open DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market (Bin check)
set_option maxRecDepth 1000000 in
theorem block12 : ∀ (g jump : Bool) (k : Fin 9) (j : Bin),
    check g jump ⟨108 + k.val, by omega⟩ j = true := by native_decide
end DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Classification.SixteenLeaf.Surgery.Market
