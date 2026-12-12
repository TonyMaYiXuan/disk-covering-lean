module

public import DiskCovering.N29.Lower.Residual.Bridge.PortOriginal
public import DiskCovering.N29.Lower.Residual.Bridge.CensusAll
meta import DiskCovering.N29.Lower.Residual.Bridge.PortOriginal
meta import DiskCovering.N29.Lower.Residual.Bridge.CensusAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow
open scoped Classical
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_tests : ∀ (h : H) (p : Shape),verified h p=true := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

/-- Every original survivor retains its exact central sites. If the central labels
do not realize any of the three source disks, every one of the 108 candidate maps
has a particular original triangle absent from the block. -/
def SignedInput (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) :=
  ∃ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id,∃ g : Run→ℕ,∃ f : Bool,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.signed i ∧ sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i ∧
    «matches» g f=true ∧ ∃ R : Physical D x g,∃ L : Central R f Q,
    ((∃ p b u swap,Fits L p b u swap) ∧ (∀ h : H,cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (inside R f j)))≤r^2)) ∨
      ∀ p b u swap,∃ j,trueFace L p b u swap j∉onBlock D.labels.1 Q

theorem original {x : Fin n} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
    (survivor : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Census.SignedCode D x) (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : SignedInput D Q x := by
  obtain ⟨i,g,f,sg,id,mirror,⟨R⟩⟩ := survivor
  obtain ⟨L⟩ := original_central R T f A M W hu hn P hs
  refine ⟨i,g,f,sg,id,mirror,R,L,?_⟩
  by_cases has : ∃ p b u swap,Fits L p b u swap
  · obtain ⟨p,b,u,swap,fit⟩ := has
    exact Or.inl ⟨⟨p,b,u,swap,fit⟩,fun h => charged L p b u swap fit M.covering h (all_tests h p)⟩
  · apply Or.inr
    intro p b u swap
    by_contra! absent
    exact has ⟨p,b,u,swap,absent⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
