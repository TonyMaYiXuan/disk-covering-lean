module

public import DiskCovering.N29.Lower.Residual.Bridge.Ports
public import DiskCovering.N29.Lower.B18.TwoDeep

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

def inside (R : Physical D x g) (f : Bool) (j : S) := R.label (oldSite g f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)))

theorem shell_labels (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) :
    Function.Injective (inside R f) ∧ ∀ j,inside R f j∈Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by
  let raw := fun j : S => R.label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j))
  let turn := fun j : S => if f then -j else j
  have turnId : inside R f=raw∘turn := by
    funext j
    apply congrArg R.label
    exact (by decide : ∀ (f : Bool) (h : Slot) (j : S),
      (match slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)) with
      | .inl a => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.site f a)
      | .inr i => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (if f then h-i else i))=
      DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (if f then -j else j))) f (pivot g) j
  rw [turnId]
  have injective : Function.Injective raw := R.label.injective.comp (by decide : Function.Injective (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner∘DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell))
  refine ⟨injective.comp ((by decide : ∀ f : Bool,Function.Injective (fun j : S => if f then -j else j)) f),?_⟩
  obtain ⟨b,u,ring⟩ := R.rim
  let o := fun k : Slot => R.label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k)
  have own (k : Slot) : o k∈positiveOwners d := by
    change R.label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k)∈positiveOwners d
    rw [ring,←(rim17 D b).2.1];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have all (j) (m : j∈positiveOwners d) : ∃ k,o k=j := by
    obtain ⟨t,_,id⟩ := Finset.mem_image.mp ((rim17 D b).2.1.symm ▸ m)
    exact ⟨t-u,(ring _).trans (by rw [show u+(t-u)=t by abel];exact id)⟩
  intro k
  let j := turn k
  have sep (k : Slot) : raw j≠o k := R.label.injective.ne ((by decide : ∀ (j : S) (k : Slot),
    DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)≠DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k) j k)
  have leaf : raw j≠x := by rw [←R.leaf];exact R.label.injective.ne ((by decide : ∀ j : S,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)≠DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9) j)
  have jq : raw j∈Q := (site_cases x T.alone (raw j)).resolve_right (fun h => h.elim
    (fun ho => by obtain ⟨k,eq⟩ := all _ ho;exact sep k eq.symm) leaf)
  obtain ⟨t,hit⟩ := (by decide : ∀ j : S,∃ t : Run,walk t=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j) j
  let idx : Slot := Fin.ofNat 17 (startAt g t+g t)
  let tri : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site := {DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk t),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (t+1)),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer idx}
  have m : tri∈centers g := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  have a : raw j∈tri.image R.label := Finset.mem_image_of_mem _ (by simp [tri,hit])
  have b : o idx∈tri.image R.label := Finset.mem_image_of_mem _ (by simp [tri])
  exact Finset.mem_filter.mpr ⟨jq,o idx,own idx,mem_neighbors.mp (adjacent_of_face (R.triangles tri m) (sep idx) a b)⟩

structure Central (R : Physical D x g) (f : Bool) (Q : Finset (Fin n)) where
  label : C ↪ Fin n
  image : Finset.univ.image label=Q
  same : ∀ j,label (shellNode j)=inside R f j
  deeps : Q\Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={label 9,label 10}
  adjacent : label 10∈neighbors D.labels.1 (label 9)
  both : ((onBlock D.labels.1 Q).filter (fun t => label 9∈t ∧ label 10∈t)).card=2

theorem original_central (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : Nonempty (Central R f Q) := by
  let V := Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  have sz : V.card=9 := P.size_eq.symm.trans hs
  obtain ⟨a,b,ab,pair,edge,two,_⟩ := two_deep_edge D A M W hu (by have eleven := T.eleven; omega) (by omega) T.eleven sz
  let y := inside R f
  obtain ⟨inj,mem⟩ := shell_labels R T f
  have aq : a∈Q\V := pair.symm ▸ (by simp)
  have bq : b∈Q\V := pair.symm ▸ (by simp)
  let lab : C→Fin n := fun k => if h : k.val<9 then y ⟨k.val,h⟩ else if k=9 then a else b
  have sh (j : S) : lab (shellNode j)=y j := by simp [lab,shellNode,j.isLt]
  have la : lab 9=a := by norm_num [lab]
  have lb : lab 10=b := by norm_num [lab]
  have cases' (k : C) : k=9 ∨ k=10 ∨ ∃ j,k=shellNode j :=
    (by decide : ∀ k : C,k=9 ∨ k=10 ∨ ∃ j,k=shellNode j) k
  have ya (i : S) : y i≠a := fun eq => (Finset.mem_sdiff.mp aq).2 (eq ▸ mem i)
  have yb (i : S) : y i≠b := fun eq => (Finset.mem_sdiff.mp bq).2 (eq ▸ mem i)
  have distinct : Function.Injective lab := by
    intro i j eq
    rcases cases' i with rfl|rfl|⟨s,rfl⟩ <;> rcases cases' j with rfl|rfl|⟨t,rfl⟩
    all_goals first
      | rfl
      | simp only [la,lb,sh] at eq
        first
        | exact (ab eq).elim
        | exact (ab eq.symm).elim
        | exact (ya _ eq).elim
        | exact (yb _ eq).elim
        | exact (ya _ eq.symm).elim
        | exact (yb _ eq.symm).elim
        | exact congrArg shellNode (inj eq)
  let L : C ↪ Fin n := ⟨lab,distinct⟩
  have sub : Finset.univ.image L⊆Q := by
    intro j h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    change lab k∈Q
    rcases cases' k with rfl|rfl|⟨t,rfl⟩
    · rw [la];exact (Finset.mem_sdiff.mp aq).1
    · rw [lb];exact (Finset.mem_sdiff.mp bq).1
    · rw [sh];exact (Finset.mem_filter.mp (mem t)).1
  have im := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ L.injective,Finset.card_univ,Fintype.card_fin,T.eleven])
  refine ⟨⟨L,im,sh,?_,?_,?_⟩⟩
  · change _={lab 9,lab 10};rw [la,lb];exact pair
  · change lab 10∈neighbors _ (lab 9);rw [la,lb];exact edge
  · change ((onBlock _ _).filter (fun t => lab 9∈t ∧ lab 10∈t)).card=2;rw [la,lb];exact two

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
