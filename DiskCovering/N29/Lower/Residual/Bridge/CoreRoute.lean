module

public import DiskCovering.N29.Lower.Residual.Bridge.CoreShapes
public import DiskCovering.N29.Lower.Residual.Bridge.SignedScope
public import DiskCovering.N29.Lower.Residual.Bridge.SignedCubic
public import DiskCovering.N29.Lower.Residual.Bridge.SignedQuartic
public import DiskCovering.N29.Lower.Residual.Bridge.SignedRaised
public import DiskCovering.N29.Lower.Residual.Bridge.SignedGram

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow Twelve.Receiver.BridgeLeaf.EnergyRow
open scoped Classical
noncomputable section

private theorem untested {i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id} {k : Key} (id : address i=k.val) (fail : test i k=false)
    {j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id} {a : Key} (pay : address j=a.val ∧ test j a=true) : i≠j := by
  rintro rfl
  have h : (k.val:ℤ)=a.val := id.symm.trans pay.1
  have eq : k=a := Fin.ext (by exact_mod_cast h)
  have clash := (congrArg (test i) eq).trans pay.2
  simp [fail] at clash

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
def CoreWith (lower : ℕ) (eligible : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id→Prop) (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) :=
  ∃ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id,∃ k : Key,∃ g : Run→ℕ,∃ f : Bool,address i=k.val ∧ test i k=false ∧
    (i≠67 ∧ i≠114 ∧ i≠662 ∧ i≠2670) ∧ sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i ∧ «matches» g f=true ∧
    ∃ R : Physical D x g,∃ L : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Central R f Q,FanCounts D Q (L.label 9) (L.label 10) ∧
    ((eligible i ∧ (∃ p b u swap,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Fits L p b u swap) ∧ ∀ h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)))≤r^2) ∨
      ((∀ p b u swap,∃ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.trueFace L p b u swap j∉onBlock D.labels.1 Q) ∧
        ∃ z∈Q \ Classification.Eighteen.shell Q (positiveOwners d) D.labels.1,
          (z=L.label 9 ∨ z=L.label 10) ∧ lower≤(neighbors D.labels.1 z).card ∧ (neighbors D.labels.1 z).card≤5))

abbrev CoreScope (eligible : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id→Prop) (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) :=
  CoreWith 4 eligible D Q x

abbrev CoreRemaining (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) := CoreScope (fun _ => True) D Q x

theorem core_remaining {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}
    (S : Outstanding D Q x) (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : CoreRemaining D Q x := by
  obtain ⟨i,k,g,f,id,fail,src,mirror,R,L,top⟩ := S
  obtain ⟨a,b,c,e⟩ : i≠67 ∧ i≠114 ∧ i≠662 ∧ i≠2670 :=
    ⟨untested id fail (a:=0) cubic_probe,untested id fail (a:=9) quartic_probe,untested id fail (a:=154) raised_probe,untested id fail (a:=814) gram_probe⟩
  refine ⟨i,k,g,f,id,fail,⟨a,b,c,e⟩,src,mirror,R,L,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.counts L T A P hs,?_⟩
  rcases top with win|lost
  · exact Or.inl ⟨trivial,win⟩
  · refine Or.inr ⟨lost,?_⟩
    have either : (neighbors D.labels.1 (L.label 9)).card<6 ∨ (neighbors D.labels.1 (L.label 10)).card<6 := by
      by_contra! high
      obtain ⟨p,b,u,swap,good⟩ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.fit_of_six L T mirror A M W hu hn P hs high.1 high.2
      obtain ⟨j,bad⟩ := lost p b u swap
      exact bad (good j)
    rcases either with low|low
    · have at₉ : L.label 9∈Q \ Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by rw [L.deeps];simp
      exact ⟨L.label 9,at₉,Or.inl rfl,(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.deep_degree T A at₉).1,by omega⟩
    · have at₁₀ : L.label 10∈Q \ Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by rw [L.deeps];simp
      exact ⟨L.label 10,at₁₀,Or.inr rfl,(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.deep_degree T A at₁₀).1,by omega⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows
