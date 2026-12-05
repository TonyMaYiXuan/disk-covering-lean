module

public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock001.Check
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.RowSound

@[expose] public section

namespace DiskCovering.N27.Classification.B16AreaEight.ShapeBlock001

def shapes : ShapeBlock := checkedShapes (eightRows DiskCovering.N27.Area.Signed16.Block001.certified) rows matched

end DiskCovering.N27.Classification.B16AreaEight.ShapeBlock001
