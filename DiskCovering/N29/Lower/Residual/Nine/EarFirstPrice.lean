module

public import DiskCovering.N29.Lower.Residual.Nine.EarFirstData
public import DiskCovering.N29.Lower.Residual.Twelve.IrregularReal
public import DiskCovering.N29.Lower.Residual.Bridge.SignedCircle
meta import DiskCovering.N29.Lower.Residual.Nine.EarFirstData
meta import DiskCovering.N29.Lower.Residual.Twelve.IrregularReal
meta import DiskCovering.N29.Lower.Residual.Bridge.SignedCircle

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.First
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (weights)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows DiskCovering.Energy DiskCovering.Energy.Graph
open Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open scoped Classical BigOperators
noncomputable section

def keep (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep (terminal table weights) p
def terms (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) : ℚ×ℚ := (2*(keep p:ℚ),0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem network_gate : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (certificate table weights (terminal table weights))=true ∧
    ∀ p,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep output p=keep p := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original_price : ∀ t,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget weights+1≤Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient .gram terms t := by native_decide

theorem impossible {r : ℝ} {z : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Node→Point} {g : Slot→ℝ} (ord : OrderedAnchors (fun i => z (qNode i)) g)
    (rods : ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod,sqDist (z (edge table e).1) (z (edge table e).2)≤r^2) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  have cap := expense table weights network_gate.1 hr hu rods
  have triangle (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) (h : ¬p.1<p.2) : terms p=(0,0) := by simp [terms,keep,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep,h]
  have paid := Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.price .gram terms (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget weights+1) triangle original_price ord
  have metric : terminalValue terms (fun i => z (qNode i))=
      ∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,(keep p:ℝ)*sqDist (z (qNode p.1)) (z (qNode p.2)) := by
    unfold terminalValue
    apply Finset.sum_congr rfl;intro p _
    dsimp only [terms];push_cast;ring
  rw [metric] at paid
  change (∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,(keep p:ℝ)*sqDist (z (qNode p.1)) (z (qNode p.2)))≤(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.budget weights:ℝ) at cap
  push_cast at paid
  linarith only [cap,paid]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.First
