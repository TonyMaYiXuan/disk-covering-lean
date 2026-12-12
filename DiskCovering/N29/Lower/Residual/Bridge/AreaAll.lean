module

public import DiskCovering.N29.Lower.Residual.Bridge.AreaCheck
public import DiskCovering.N29.Lower.Residual.Bridge.PortAll
meta import DiskCovering.N29.Lower.Residual.Bridge.AreaCheck
meta import DiskCovering.N29.Lower.Residual.Bridge.PortAll
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block000
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block001
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block002
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block003
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block004
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block005
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block006
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block007
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block008
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block009
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block010
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block011
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block012
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block013
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block014
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block015
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block016
import DiskCovering.N29.Lower.Residual.Bridge.AreaSlices.Block017

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
open AreaSlices.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea (areaBlock000 areaBlock001 areaBlock002 areaBlock003 areaBlock004 areaBlock005 areaBlock006 areaBlock007 areaBlock008 areaBlock009 areaBlock010 areaBlock011 areaBlock012 areaBlock013 areaBlock014 areaBlock015 areaBlock016 areaBlock017)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow Twelve.Receiver.BridgeLeaf.EnergyRow
open scoped Classical
noncomputable section

def census := (List.finRange 281).all check
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem accepted : census=true := by
  apply census_of_slices (width := 16) (numBlocks := 18) (by decide) (by decide)
  intro block
  fin_cases block
  · exact areaBlock000
  · exact areaBlock001
  · exact areaBlock002
  · exact areaBlock003
  · exact areaBlock004
  · exact areaBlock005
  · exact areaBlock006
  · exact areaBlock007
  · exact areaBlock008
  · exact areaBlock009
  · exact areaBlock010
  · exact areaBlock011
  · exact areaBlock012
  · exact areaBlock013
  · exact areaBlock014
  · exact areaBlock015
  · exact areaBlock016
  · exact areaBlock017

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

def Unpaid (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) :=
  ∃ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id,∃ g : Run→ℕ,∃ f : Bool,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.signed i ∧ (∀ j : Id,i≠src j) ∧
    sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i ∧ «matches» g f=true ∧ ∃ R : Physical D x g,∃ L : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Central R f Q,
    ((∃ p b u swap,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Fits L p b u swap) ∧ (∀ h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)))≤r^2)) ∨
      ∀ p b u swap,∃ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.trueFace L p b u swap j∉onBlock D.labels.1 Q

theorem remaining {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}
    (S : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SignedInput D Q x) (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : Unpaid D Q x := by
  obtain ⟨i,g,f,type,source,ok,R,L,charge⟩ := S
  refine ⟨i,g,f,type,fun j eq => ?_,source,ok,R,L,charge⟩
  exact excluded j (List.all_eq_true.mp accepted j (List.mem_finRange _)) R T f (eq ▸ source) ok A M W hu hn P hs

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
