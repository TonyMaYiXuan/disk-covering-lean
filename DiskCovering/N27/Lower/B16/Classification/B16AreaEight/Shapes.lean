module

public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock000
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock001
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock002
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock003
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock004
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock005
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ShapeBlock006

@[expose] public section

namespace DiskCovering.N27.Classification.B16AreaEight

def shapes : ShapeBlock := joinShapes [
  DiskCovering.N27.Classification.B16AreaEight.ShapeBlock000.shapes,
  DiskCovering.N27.Classification.B16AreaEight.ShapeBlock001.shapes,
  DiskCovering.N27.Classification.B16AreaEight.ShapeBlock002.shapes,
  DiskCovering.N27.Classification.B16AreaEight.ShapeBlock003.shapes,
  DiskCovering.N27.Classification.B16AreaEight.ShapeBlock004.shapes,
  DiskCovering.N27.Classification.B16AreaEight.ShapeBlock005.shapes,
  DiskCovering.N27.Classification.B16AreaEight.ShapeBlock006.shapes
]

end DiskCovering.N27.Classification.B16AreaEight
