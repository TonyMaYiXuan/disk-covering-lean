module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Block000
public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Block001
public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Block002
public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Block003
public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Block004

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Five
def witness : Role→Cert := ![row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
theorem accepted (r : Role) : Accept r (witness r) := by
  fin_cases r <;> first | exact accept0 | exact accept1 | exact accept2 | exact accept3 | exact accept4 | exact accept5 | exact accept6 | exact accept7 | exact accept8 | exact accept9
end DiskCovering.N30.Lower.Classification.EighteenFan.Five
