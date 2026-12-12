module

public import DiskCovering.N29.Lower.Residual.Nine.EarLocalShapes
public import DiskCovering.N29.Lower.Residual.Nine.EarCorePaid

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open DiskCovering.N29.Lower.Residual.Receiver (shell)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

structure Receipt (K : Canonical B) extends DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.Low K where
  localPatch : Data K

theorem selected (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29)
    (full : Q=Finset.univ \ positiveOwners d) (aut : Autonomous d m r D.labels Q) (win : CountWindow d r)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) : Nonempty (Receipt K) := by
  obtain ⟨R⟩:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice.remaining K M hn full coarse cap
  have num : Q.card=12 := by
    have H:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    rw [←full,hb,Finset.card_univ,Fintype.card_fin] at H;omega
  have choice:=chord_or_patch P hs num R.low
  have face : EarFace P hs ∨ Nonempty (Patch P hs) :=
    choice.imp (original_ear B full aut M win cap (by omega)) id
  have transport:=patch_slots K.read.origin K.read.flip (patch_geometry M.covering face)
  have eq : (fun j=>patchSite P hs (siteTurn K.read.origin K.read.flip j))=K.s := by
    funext j;exact (B.shell _).symm
  rw [eq] at transport
  obtain ⟨E⟩:=from_slots K transport
  exact ⟨⟨R,E⟩⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
