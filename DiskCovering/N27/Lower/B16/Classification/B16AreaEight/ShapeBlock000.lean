module

public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock000.Check
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.RowSound

@[expose] public section

namespace DiskCovering.N27.Classification.B16AreaEight.ShapeBlock000

def shapes : ShapeBlock := checkedShapes (eightRows DiskCovering.N27.Area.Signed16.Block000.certified) rows matched

end DiskCovering.N27.Classification.B16AreaEight.ShapeBlock000
