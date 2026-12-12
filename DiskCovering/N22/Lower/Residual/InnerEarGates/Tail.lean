module

public import DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band00
meta import DiskCovering.N22.Lower.Residual.Compact.InnerEarGates.Band00

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.InnerEarGates.Tail

open Compact.RectanglePrimitives

def intercept : ℚ := (9605617/50000000)

def cap : BallCap := ⟨true,(214903/1000000)⟩

def check : Bool :=
  ballCheck (8/5) 1 0 cap &&
  decide (∀ i : Fin Compact.RectangleData.arcCount,
    (Compact.RectangleData.pairedTail false i).ball.upper+
      (7/10)*Compact.RectangleData.arcCut i.succ ≤ intercept)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : check=true := by native_decide

theorem strict_budget :
    5*(intercept : ℝ)+(cap.upper : ℝ)-(7/10 : ℝ)*(1-9*arcCap)<1 := by
  norm_num [intercept,cap,arcCap]

end DiskCovering.N22.Lower.Residual.InnerEarGates.Tail
