module

public import DiskCovering.N29.Lower.B16.OuterAttachment
public import DiskCovering.N29.Lower.B16.Leaf.Mirror
meta import DiskCovering.N29.Lower.B16.OuterAttachment

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
open Geometry.Rod (orient)
open OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open scoped BigOperators Classical Fin.NatCast
variable {k:ℕ} [NeZero k]
def raw (g:Fin k→ℕ) (f:Bool) (a j:Fin k) :=g (if f then a-j else a+j)
def oldShell (f:Bool) (a j:Fin k) :=if f then a-j else j-a
def offset (g:Fin k→ℕ) (f:Bool) (a:Fin k) : O:=
  let j:=oldShell f a 0
  ((OwnerAnnulus.Sixteen.Wide.Paths.startAt (raw g f a) j.val+(if f then raw g f a j else 0):ℕ):O)
def oldOwner (shift:O) (f:Bool) (i:O) :=if f then shift-i else shift+i
def oldHand (shift:O) (f:Bool) (i:O) :=shift+Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand f i
def oldSite (g:Fin k→ℕ) (f:Bool) (a:Fin k) (i:Fin (k+16)) : Fin (k+16):=
  if h:i.val<k then shellSite (oldShell f a ⟨i.val,h⟩) else ownerSite (oldOwner (offset g f a) f ⟨i.val-k,by omega⟩)
def Aligned (g:Fin k→ℕ) (N:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (k+16) (k+16)) (f:Bool) (a:Fin k) : Prop:=
  (∀ i,N.owners i=ownerSite i) ∧ ∀ t,Owns (raw g f a) ((Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (N.faces.get t)).image (oldSite g f a))
instance (g:Fin k→ℕ) (N:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (k+16) (k+16)) (f:Bool) (a:Fin k) : Decidable (Aligned g N f a):=by unfold Aligned;infer_instance
private theorem ends : ∀ (s:O) (f:Bool) (i:O),oldOwner s f i=(if f then oldHand s f i+1 else oldHand s f i) ∧
    oldOwner s f (i+1)=(if f then oldHand s f i else oldHand s f i+1) := by native_decide

theorem exclude {r:ℝ} (hr:0≤r) (cap:r≤(Root.cap:ℝ)) (g:Fin k→ℕ) {h:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn h r)
    (N:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network (k+16) (k+16)) (paid:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked N=true)
    (f:Bool) (a:Fin k) (known:Aligned g N f a) (same:h=raw g f a) : False := by
  let s:=offset g f a
  let c:=fun t=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (location C (oldSite g f a t))
  let q:=fun i : O=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (C.hand (oldHand s f i))
  obtain ⟨ang,ordered⟩:=Leaf.Classification.SixteenLeaf.Trace.RunBook.ordering f _ _ (Leaf.Classification.SixteenLeaf.Trace.RunBook.shift C.ordered s)
  apply Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.exclude N paid hr cap q ang ordered c
  · intro t
    have aligned:=known.2 t;rw [←same] at aligned
    obtain ⟨w,actual⟩:=actual_row C aligned
    exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,fun i hi=>by dsimp only [c];rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient];exact actual _ (Finset.mem_image_of_mem _ hi)⟩
  · intro i
    have bound:=C.seam (oldHand s f i)
    have eq:=ends s f i
    have own (t:O) : oldSite g f a (N.owners t)=ownerSite (oldOwner s f t) := by
      rw [known.1];simp [oldSite,ownerSite,s,show ¬k+t.val<k by omega]
    simp only [c,q,own,outer_loc,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    rw [eq.1,eq.2];cases f <;> simp_all
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
