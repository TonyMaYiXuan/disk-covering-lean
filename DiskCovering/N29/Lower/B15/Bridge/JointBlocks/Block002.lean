module

public import DiskCovering.N29.Lower.B15.Bridge.JointFirst
meta import DiskCovering.N29.Lower.B15.Bridge.JointFirst

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Classification.FifteenBridgeTrace.RunBook.Joint
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint (checked price)

def block2Rows : Bool :=
  (List.finRange 507).all fun i =>
    if 120 ≤ i.val ∧ i.val < 154 ∧ i ≠ 27 ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i = (-1) then checked i else true

theorem block2 : block2Rows = true := by native_decide

end DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Classification.FifteenBridgeTrace.RunBook.Joint
