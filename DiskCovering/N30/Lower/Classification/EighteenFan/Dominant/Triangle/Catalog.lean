module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block000
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block001
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block002
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block003
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block004
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block005
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block006
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block007
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block008
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Block009

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle

def source : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role→I→Row := ![Block000.row,Block001.row,Block002.row,Block003.row,Block004.row,Block005.row,Block006.row,Block007.row,Block008.row,Block009.row]
theorem accepted (r : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role) (p : I) : Accepted (edges 1 4) r p (source r p) := by
  fin_cases r <;> first | exact Block000.accepted p | exact Block001.accepted p | exact Block002.accepted p | exact Block003.accepted p | exact Block004.accepted p | exact Block005.accepted p | exact Block006.accepted p | exact Block007.accepted p | exact Block008.accepted p | exact Block009.accepted p

end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle
