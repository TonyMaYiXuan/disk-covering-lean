module

public import DiskCovering.N29.Lower.Residual.Bridge.AreaBounds
public import DiskCovering.N29.Lower.Residual.Bridge.PortOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches
open scoped Classical Fin.NatCast
noncomputable section

private theorem dihedral (h : S≃S) (step : ∀ i,closeStep (h i) (h (i+1))) :
    ∃ b u,∀ i,h i=spin b u i := by
  let b := decide (h 1≠h 0+1)
  have one : h 1=spin b (h 0) 1 := by
    rcases step 0 with neg|pos
    · have ne : h 1≠h 0+1 := by
        intro yes
        change h 0=h 1+1 at neg
        exact (by decide : ∀ i : S,i≠i+1+1) _ (by simpa only [yes] using neg)
      have eq : h 1=h 0-1 := by
        change h 0=h 1+1 at neg
        rw [neg]
        abel
      have pick : b=true := decide_eq_true ne
      rw [pick]
      simpa only [spin,ite_true,sub_eq_add_neg] using eq
    · change h 1=h 0+1 at pos
      have pick : b=false := decide_eq_false_iff_not.mpr (fun ne => ne pos)
      rw [pick]
      exact pos
  refine ⟨b,h 0,?_⟩
  have z : h 0=spin b (h 0) 0 := by cases b <;> simp [spin]
  have aux (k : ℕ) : h (k:S)=spin b (h 0) (k:S) ∧ h ((k:S)+1)=spin b (h 0) ((k:S)+1) := by
    induction k with
    | zero => simpa using And.intro z one
    | succ k ih =>
      simp only [Nat.cast_succ]
      refine ⟨ih.2,?_⟩
      have after := step ((k:S)+1)
      have ne := h.injective.ne ((by decide : ∀ j : S,j+1+1≠j) (k:S))
      rw [ih.2] at after
      rw [ih.1] at ne
      exact (by decide : ∀ (b : Bool) (u k v : S),closeStep (spin b u (k+1)) v → v≠spin b u k →
        v=spin b u (k+1+1)) b (h 0) (k:S) _ after ne
  intro i
  have eq : (i.val:S)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [eq] using (aux i.val).1

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

theorem aligned (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) (mirror : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    {v o : S→Fin n} (N : NineLabels (Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o) :
    ∃ b u,∀ j,v j=inside R f (spin b u j) := by
  have lab := shell_labels R T f
  obtain ⟨s,es,as⟩ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.cycle_indices A P hs (inside R f) lab.1 lab.2 (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.supports R f mirror)
  obtain ⟨t,et,at'⟩ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.cycle_indices A P hs v N.1
    (fun j => N.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) (fun j => ⟨o j,N.2.2.1 j,by
    simpa only [(by decide : ∀ j : S,finRotate 9 j=j+1)] using N.2.2.2 j⟩)
  obtain ⟨b,u,left⟩ := dihedral s as
  obtain ⟨a,v',right⟩ := dihedral t at'
  obtain ⟨c,w,id⟩ := (by decide : ∀ (b a : Bool) (u v : S),∃ c w,∀ j,
    spin b u (spin c w j)=spin a v j) b a u v'
  refine ⟨c,w,fun j => (et j).trans (?_ : patchSite P hs (t j)=inside R f (spin c w j))⟩
  rw [es,left,right,id]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
