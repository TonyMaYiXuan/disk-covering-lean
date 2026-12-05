module

public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock001.Data
meta import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock001.Data
public import DiskCovering.N27.Lower.B16.Area.Block001
meta import DiskCovering.N27.Lower.B16.Area.Block001

@[expose] public section

namespace DiskCovering.N27.Classification.B16AreaEight.ShapeBlock001

theorem matched : bindValues (eightValues DiskCovering.N27.Area.Signed16.Block001.certified.val) rows = true := by native_decide

end DiskCovering.N27.Classification.B16AreaEight.ShapeBlock001
