module

public import DiskCovering.N29.Lower.Residual.Nine.EarLocalKeys
public import DiskCovering.N29.Lower.Residual.Nine.EarTightWindow

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical

def markedList (p : Key) : Array ℕ :=
  if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p then ((marked p).map Fin.val).toArray else #[ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.start p).val,(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.start p+1).val,(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.start p+2).val ]
def «matches» (p : Key) (v : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) := (v.kind==(if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p then "fan" else "diag")) && (v.marks==markedList p)
def pick (p : Key) (v : Array DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Patch) := v.toList.find? («matches» p)

def weightFrom (p : Key) (v : Array ℤ) (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.Tags p) : ℤ :=
  let nx:=lengthExtra p;let h:=(extraFaces p).length
  if i.val<271 then v.getD (nx+i.val+(if i.val<185 then 0 else 2*h)) 0
  else if i.val-271<nx then v.getD (i.val-271) 0
  else if i.val-271<nx+2*h then v.getD (185+(i.val-271)) 0
  else 1
def baseCells (w : Slot→ℕ) := accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)
def paid (p : Key) (w : Slot→ℕ) (v : Array ℤ) : Bool :=
  let c:=weightFrom p v;let b:=family p (baseCells w)
  decide (v.size=271+lengthExtra p+2*(extraFaces p).length ∧ (faces w).length=26 ∧ realFaces w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) ∧ within w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) &&
    (numeric c b && pd (combined (lift DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.embed objective) c b))

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
