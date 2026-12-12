module

public import DiskCovering.N29.Lower.B16.Leaf.First
meta import DiskCovering.N29.Lower.B16.Leaf.First

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot)
open Residual.Bridge.Receiver.BridgeLeaf (NoChord)
open scoped Classical BigOperators
noncomputable section

/-- All 8008 raw distributions are checked in the input order of their
570 surviving physical classes. -/
def other := (choices 11 6).all (fun l =>
  if ∀ j,asWord l j=firstCut j then true else checkWord (asWord l))
set_option maxRecDepth 100000 in
theorem other_checked : other=true := by native_decide
theorem verified : family=true := by
  apply List.all_eq_true.mpr
  intro l hl
  by_cases e : ∀ j,asWord l j=firstCut j
  · simpa only [funext e] using first_cycle.2.2.2
  · simpa only [e,ite_false] using List.all_eq_true.mp other_checked l hl

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

theorem locate {x : Fin n} {g : Run→ℕ} (R : Physical D x g)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (len : (∑ j,g j)=16) (leaf : 2≤g 1)
    (pos : ∀ e : Fin 8,0<g (ordinary e)) :
    ∃ i : Id,sourceFor g (back g)=originalWord i ∧ «matches» g (back g)=true := by
  obtain ⟨m,route⟩ := Bool.and_eq_true_iff.mp (covered verified len leaf pos)
  obtain ⟨u,H⟩ := feasible R (back g) m hc hu
  unfold destination at route
  dsimp only at route
  split at route
  next => exact (reject_sound _ _ route u H).elim
  next =>
    split at route
    next => exact ⟨_,funext (of_decide_eq_true route),m⟩
    next => cases route

/-- Actual bridge leaf, actual shell origin, the full positive sixteen
anchor order and unique source key, on the original weak diagram. -/
structure Sourced (D : PhysicalDiagram d mark r) (x y : Fin n) (v : Fin 9→Fin n) where
  idx : Id
  g : Run→ℕ
  ring : Physical D x g
  parent : ring.label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0)=y
  aligned : ∃ c : Fin 9,∃ b : Bool,∀ j : Fin 9,ring.label (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.shell j))=v (c+(if b then -j else j))
  word : sourceFor g (back g)=originalWord idx
  mirror : «matches» g (back g)=true
  geometry : ChargePlacement (originalWord idx) r
  anchors : geometry.anchor=fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (back g) (ring.hand (oldHand g (back g) i))
  centers_eq : geometry.center=fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (back g) (d (ring.label (oldSite g (back g) i)))

theorem original (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) {v o : Fin 9→Fin n}
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) (injective : Function.Injective o)
    (H : NoChord D) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    {x y : Fin n} (leaf : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y) : Nonempty (Sourced D x y v) := by
  obtain ⟨g,len,cut,pos,R,parent,align⟩ := original_rods (hb:=hb) A M hu P hs L inc injective H noOOO leaf
  obtain ⟨i,eq,fit⟩ := locate R M.covering hu len cut pos
  obtain ⟨U,h,c⟩ := source_geometry R (back g) fit
  have carry {g h : Run→ℕ} (same : g=h) (V : ChargePlacement g r) :
      ∃ Y : ChargePlacement h r,Y.anchor=V.anchor ∧ Y.center=V.center := by
    subst h
    exact ⟨V,rfl,rfl⟩
  obtain ⟨Y,qh,qc⟩ := carry eq U
  exact ⟨⟨i,g,R,parent,align,eq,fit,Y,qh.trans h,qc.trans c⟩⟩

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census
