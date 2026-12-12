module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordStokes
public import DiskCovering.N29.Lower.Residual.Nine.EarClippedBank

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (exterior winding)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt)
open DiskCovering.N29.Lower.Residual.Receiver (kept)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain Classification.OriginalArea Exact.Interval
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

structure Account (K : Canonical B) extends DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.Outstanding K where
  orientation : Orientation D.labels
  cells : Slot→Radial
  enclosed : ∀ i,Contains (bin (cells i)) (length (B17.K11.Classification.SeventeenEleven.scaled d (ownerAt D hb i)))
  charged : ∀ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),let b:=decide (i∈origins D hb);let j:=B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
    let two:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep
    (price two:ℝ)*B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (weight two b (cells i) (cells j)):ℝ)≤
      clippedFlux D hb i-(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw orientation d (B17.K11.Classification.SeventeenEleven.Ear.Many.face B.exterior.actual i)
  winding : 2*Real.pi≤∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i

theorem account (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) : Nonempty (Account K) := by
  obtain ⟨R⟩:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.remaining K M hn coarse cap
  obtain ⟨T,_⟩:=R.subset_bound
  obtain ⟨v,radii,pay⟩:=original_prices B.exterior M coarse cap T (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep)
  exact ⟨⟨R,T,v,radii,pay,turns B.exterior M⟩⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
