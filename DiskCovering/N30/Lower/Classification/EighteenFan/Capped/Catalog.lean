module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Block000
public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Block001
public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Block002
public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Block003
public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Block004

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Capped
def source : Shape→DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role→DiskCovering.N30.Lower.Classification.EighteenFan.Five.Stress 57 := ![Block000.row,Block001.row,Block002.row,Block003.row,Block004.row]
theorem checked (s : Shape) (r : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role) : Checked s r (source s r) := by
  fin_cases s <;> first | exact Block000.accepted r | exact Block001.accepted r | exact Block002.accepted r | exact Block003.accepted r | exact Block004.accepted r
end DiskCovering.N30.Lower.Classification.EighteenFan.Capped
