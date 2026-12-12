module

public import DiskCovering.N29.Lower.B16.K11.PortInput
public import DiskCovering.N29.Lower.B16.K11.AnchorWindowTable
public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
public import DiskCovering.N29.Root.Input
meta import DiskCovering.N29.Lower.B16.K11.PortInput
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowTable
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section
def cost (w : S→Nat) (m : T) : Item→ℚ
  | .hand _=>2*Root.cap^2
  | .face _=>3*Root.cap^2
  | .area j=>![DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.outerCap,13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.outerCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.floor w,-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.floor w,
      24*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap,-(137/5:ℚ)] j*Root.cap^2
  | .port _=>Root.cap^2
  | .outerR _=>-(1-Root.cap)^2
  | .innerR _=>-(1-3*Root.cap)^2
  | .direction p=>(phase m p.1 p.2).intercept
  | .equalFace _ _ | .equalHand _=>0
  | .unit _=>1
def bill (i : Id) : ℚ:=
  let w:=g i;let m:=matrixAt w;let tab:=(anchored i).getD #[]
  ∑ t : Ticket,(tab.getD t.val 0:ℚ)*cost w m (item t)
def cash (i : Id):=decide (bill i<(unitPrice:ℚ)*chargedFloor)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem cash_paid : ∀ i : Id,(anchored i).isSome=true → cash i=true:=by native_decide
theorem forward_pairs : ∀ p : Fin 120,
    let ij := pairs[p.val]?.getD (0, 0)
    ij.1 < ij.2 := by native_decide
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
