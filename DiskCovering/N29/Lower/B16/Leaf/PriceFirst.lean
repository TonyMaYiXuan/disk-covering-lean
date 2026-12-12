module

public import DiskCovering.N29.Lower.B16.Leaf.Marked
public import DiskCovering.N29.Lower.B16.Leaf.Ordinary
meta import DiskCovering.N29.Lower.B16.Leaf.Marked
meta import DiskCovering.N29.Lower.B16.Leaf.Ordinary

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
set_option maxRecDepth 100000 in
theorem first_plain : ordinaryCheck 0=true := by native_decide
set_option maxRecDepth 100000 in
theorem first_marked : markedSources.get 0=31 ∧ markedCheck 0 0=true := by native_decide
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
