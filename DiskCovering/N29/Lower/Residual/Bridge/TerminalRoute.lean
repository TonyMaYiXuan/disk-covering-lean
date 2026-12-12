module

public import DiskCovering.N29.Lower.Residual.Bridge.TerminalCirculant

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}

theorem sharpen (S : CoreRemaining D Q x) (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    CoreScope (fun i => i≠3300) D Q x := by
  obtain ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,top⟩ := S
  refine ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,?_⟩
  rcases top with ⟨_,fit,port⟩|low
  · refine Or.inl ⟨?_,fit,port⟩
    rintro rfl
    exact excludes 3300 971 .quartic projected3300 checked3300 R T f src mirror A M W hu hn P hs port
  · exact Or.inr low

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
