module

public import DiskCovering.N24.Lower.B15.Rings.Phase.Data.Block000
public import DiskCovering.N24.Lower.B15.Rings.Phase.Data.Block001
public import DiskCovering.N24.Lower.B15.Rings.Phase.Data.Block002
meta import DiskCovering.N24.Lower.B15.Rings.Phase.Data.Block000
meta import DiskCovering.N24.Lower.B15.Rings.Phase.Data.Block001
meta import DiskCovering.N24.Lower.B15.Rings.Phase.Data.Block002

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.Data
def rows : List Record := P000.block.rows ++ P001.block.rows ++ P002.block.rows
theorem verified : rows.all check=true := by
  simp only [rows,List.all_append,P000.block,P000.verified,P001.block,P001.verified,P002.block,P002.verified,Bool.true_and]
theorem coverage : (List.finRange 2463).all (recognizes rows)=true := by native_decide
end DiskCovering.N24.Lower.B15.Rings.Phase.Data
