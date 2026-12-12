module

public import DiskCovering.N29.Lower.B16.Leaf.Mirror
public import DiskCovering.N29.Lower.B16.Leaf.ArcLift

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcTurnCap positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Lift
open Residual.Bridge.Receiver.BridgeLeaf (steps turnLimit liftDiff reaches lifted_step_bound physical_short_turn)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot)
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {F : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Rows} {hb : (positiveOwners d).card=16}

/-- A source's index i is an arc-start, so the reflected physical owner index is
one slot before the reflected physical arc-start. -/
def actualOwner (f : Bool) (s i : Slot) := if f then s-i-1 else s+i+1

private theorem ordinary_guard {f : Bool} {s : Slot} (label : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site ↪ Fin n)
    (faces : ∀ a∈F,a.image label∈D.labels.1)
    (owners : ∀ i,label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.ownerAt D hb (actualOwner f s i))
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∀ i j c,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Admissible F i j c →
      lift (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.turn D hb) f s j-lift (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.turn D hb) f s i≤(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.cost i j c:ℝ) := by
  let u := lift (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.turn D hb) f s
  have delta (i j) : arc u i j=liftDiff D.turns (finCongr hb.symm (first f s i j)) (finCongr hb.symm (last f s i j)) := by
    rw [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.delta];exact lift_arc _ _ _ _ _
  have nn (i j : Slot) : 0≤arc u i j := by rw [delta,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.delta];exact DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.nonnegative (hb:=hb) _ _
  have hops : ∀ (f : Bool) (s i j : Slot),steps (first f s i j) (last f s i j)=steps i j := by decide
  have upper (i j) : arc u i j≤(steps i j:ℝ)*(arcTurnCap:ℝ) := by
    rw [delta];simpa only [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.castStep,hops] using lifted_step_bound D.arcs
      (finCongr hb.symm (first f s i j)) (finCongr hb.symm (last f s i j))
  have nb {a b : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site} (ne : a≠b) (e : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.edge F a b) : label b∈neighbors D.labels.1 (label a) := by
    obtain ⟨t,m,n⟩ := e;exact adjacent_of_face (faces t t.property) (label.injective.ne ne)
      (Finset.mem_image_of_mem _ m) (Finset.mem_image_of_mem _ n)
  have reach {x a t} (mem : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.CanSee F x a t) : reaches D (label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner x)) (finCongr hb.symm (endpoint f s t)) := by
    have h := nb ((by decide : ∀ (x : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.S) (a : Slot),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner x≠DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer a) x a) mem.1
    rw [owners] at h
    have eq := (by decide : ∀ f (s a t : Slot),a=t ∨ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.next16 a=t →
      actualOwner f s a=endpoint f s t ∨ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.next16 (actualOwner f s a)=endpoint f s t) f s a t mem.2
    rcases eq with e|e
    · exact Or.inl (e ▸ h)
    · exact Or.inr ⟨_,(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.castNext hb.symm _).trans (congrArg (finCongr hb.symm) e),h⟩
  intro i j guard h
  change u j-u i≤_
  cases guard with
  | forward =>
    change j=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.next16 i at h;subst j
    have cap := upper i (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.next16 i)
    rw [(by decide : ∀ i : Slot,steps i (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.next16 i)=1) i] at cap
    simp only [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.cost,arc] at cap ⊢;push_cast at *;linarith only [cap]
  | backward =>
    change i=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.next16 j at h;subst i
    have low := nn j (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.next16 j)
    simp only [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.cost,arc] at low ⊢;linarith only [low]
  | rod wide x y a b =>
    obtain ⟨left,right,edge,cut⟩ := h
    let X := label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner x)
    let Y := label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner y)
    have path : if wide then Y∈neighbors D.labels.1 X else X=Y := by
      cases wide <;> simp only [Bool.false_eq_true,ite_false,ite_true] at edge ⊢
      · exact congrArg (fun t => label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner t)) edge
      · exact nb ((by decide : Function.Injective DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner).ne edge.1) edge.2
    have rev : if wide then X∈neighbors D.labels.1 Y else Y=X := by
      cases wide <;> simp only [Bool.false_eq_true,ite_false,ite_true] at path ⊢
      · exact path.symm
      · exact neighbor_symm path
    have cut' : (steps (finCongr hb.symm (first f s i j)) (finCongr hb.symm (last f s i j)):ℝ)*(arcTurnCap:ℝ)<1-(turnLimit wide:ℝ) := by
      rw [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.castStep,hops];exact_mod_cast cut
    have pay : arc u i j≤(turnLimit wide:ℝ) := by
      rw [delta]
      cases f
      · exact (physical_short_turn D hc hu wide path (reach left) (reach right) cut').le
      · exact (physical_short_turn D hc hu wide rev (reach right) (reach left) cut').le
    simp only [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.cost,arc] at pay ⊢;push_cast;linarith only [pay]

theorem feasible {x : Fin n} {g : Run→ℕ} (R : Physical D x g) (f : Bool) (pass : «matches» g f=true)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ u : Slot→ℝ,∀ i j c,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Admissible (centers (sourceFor g f)) i j c → u j-u i≤(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.cost i j c:ℝ) := by
  obtain ⟨hb,u,own⟩ := R.rim
  let off := if f then u+pivot g+1 else u-1
  have injective : Function.Injective (oldSite g f) := by
    have all : ∀ (k : Slot) (b : Bool),Function.Injective (fun t : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site =>
      match slotCode t with
      | .inl a => DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (site b a)
      | .inr i => DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (if b then k-i else i)) := by decide +kernel
    exact all (pivot g) f
  let lab : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site ↪ Fin n := Function.Embedding.trans ⟨oldSite g f,injective⟩ R.label
  unfold «matches» at pass
  have face (a) (h : a∈centers (sourceFor g f)) : a.image lab∈D.labels.1 := by
    have p := R.triangles _ ((of_decide_eq_true pass) a h)
    simpa [lab,Finset.image_image,Function.comp_def] using p
  have rim (i) : lab (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.ownerAt D hb (actualOwner f off i) := by
    have known : oldSite g f (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (oldOwner g f i) := by
      simp [oldSite,(by decide : ∀ i,slotCode (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=.inr i) i]
    change R.label (oldSite g f (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i))=_
    rw [known,own];congr 1
    dsimp [oldOwner,off,actualOwner];cases f <;> simp <;> abel
  exact ⟨lift (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.turn D hb) f off,ordinary_guard (f:=f) (s:=off) lab face rim hc hu⟩

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
