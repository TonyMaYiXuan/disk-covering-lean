module

public import DiskCovering.N29.Lower.Residual.Twelve.IrregularReal
meta import DiskCovering.N29.Lower.Residual.Twelve.IrregularReal

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows

theorem verifiedAll : allReal=true := by native_decide

open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9}

def Remaining (Y : Worded A Q hb P hs) : Prop := ∃ K : CanonicalAnnulus Y,∃ i : Id,K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i ∧
  (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=4 ∨ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=5 ∧
    ∃ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PatchId,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent j=(i.val:ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K j))

theorem remaining (Y : Worded A Q hb P hs) (dis : Disjoint Q (positiveOwners d))
    (many : 8≤(Finset.univ.image P.supporter).card) (geo : PatchGeometry P hs)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Remaining Y := by
  obtain ⟨K⟩ := canonical_annulus Y dis many
  exact ⟨K,area_or_patch verifiedAll K (K.patch geo) hc hu⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows
