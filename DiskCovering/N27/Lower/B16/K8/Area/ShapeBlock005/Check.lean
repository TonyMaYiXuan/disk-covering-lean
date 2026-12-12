module

public import DiskCovering.N27.Lower.B16.K8.Area.ShapeBlock005.Data
meta import DiskCovering.N27.Lower.B16.K8.Area.ShapeBlock005.Data
public import DiskCovering.N27.Lower.B16.Area.Part00
meta import DiskCovering.N27.Lower.B16.Area.Part00

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.ShapeBlock005.Classification.B16AreaEight
open DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight (bindValues eightValues)

theorem matched : bindValues (eightValues DiskCovering.N27.Lower.B16.Area.Signed16.Block005.certified.val) rows = true := by native_decide

end DiskCovering.N27.Lower.B16.K8.Area.ShapeBlock005.Classification.B16AreaEight
