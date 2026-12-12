module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinWallet
public import DiskCovering.N29.Lower.Residual.Bridge.TwinProbe
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinWallet
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinProbe

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open DiskCovering.N29.Lower.Residual.Receiver (deep)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

/- The 27 transactions and their common local checker are generated from the original
coupled-degree source. The single-row target has no dependency on this full root. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_paid : ∀ t : Kind,∀ j : Face t,Price.checked t j=true := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}

def Placed (eligible : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id→Prop) (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (g : Run→ℕ) (f : Bool),
    DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i=k.val ∧ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.test i k=false ∧ (i≠67 ∧ i≠114 ∧ i≠662 ∧ i≠2670) ∧
    sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i ∧ «matches» g f=true ∧
    ∃ R : Physical D x g,∃ L : Central R f Q,
      FanCounts D Q (L.label 9) (L.label 10) ∧ eligible i ∧ (∃ p b u swap,Fits L p b u swap) ∧
      ∀ h : H,cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (inside R f j)))≤r^2

theorem five_excluded {eligible : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id→Prop} (S : Source eligible D Q x) (T : Remaining D Q hb x)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    Placed eligible D Q x := by
  obtain ⟨s,real⟩ := S
  obtain ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,high|low⟩ := s
  · exact ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,high⟩
  · obtain ⟨_,z,deep,_,lo,hi⟩ := low
    obtain ⟨t,⟨K⟩⟩ := real ⟨z,deep,by omega⟩
    exact (contradiction K (all_paid t) T A M W hu hn P hs).elim

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
