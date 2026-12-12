module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchKernel
meta import DiskCovering.N29.Lower.Residual.Twelve.PatchKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open scoped Classical
noncomputable section

def di (k : S) : Key := ((List.finRange 282).find? (fun p=> !DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p && DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.start p==k && shape p)).getD 0
def fa (t : Finset S) : Key := ((List.finRange 282).find? (fun p=>DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p && decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p=t) && shape p)).getD 0
def active : Finset Key := Finset.univ.image di ∪ patterns.image fa
set_option maxHeartbeats 0 in
theorem catalog : (∀ k:S,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan (di k)=false ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.start (di k)=k ∧ shape (di k)=true) ∧
    (∀ t∈patterns,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan (fa t)=true ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask (fa t)=t ∧ shape (fa t)=true) ∧ active.card=72 := by native_decide

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
