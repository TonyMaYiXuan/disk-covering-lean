module

public import DiskCovering.N29.Lower.B15.Four.EvenEarOffer
meta import DiskCovering.N29.Lower.B15.Four.EvenEarOffer

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.EvenEar
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside oldShell raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open Geometry.Rod (orient)
open Geometry.Basic (length)
open Geometry.Radial (sqDist_swap)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open Port.Align (shift)
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v : S→Fin n}

def Has (i : Index.Domain.Witness.Entry) (b : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.Bit):Prop:=
  ∃ j : S,j.val%2=b.val ∧ DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut.near (Index.Domain.Witness.graph i) (shellId j) (shellId (j+2))
instance (i : Index.Domain.Witness.Entry) (b : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.Bit) : Decidable (Has i b):=by unfold Has;infer_instance
def Both (i : Index.Domain.Witness.Entry):Prop:=∀ b,Has i b
instance (i : Index.Domain.Witness.Entry) : Decidable (Both i):=by unfold Both;infer_instance
set_option maxHeartbeats 0 in
theorem counts : (old.filter (fun i=>decide (Both (Tariff.Mask.Book.originalId i)))).length=222 ∧
    (additional.filter (fun i=>decide (Both (Tariff.Mask.Book.supplementaryId i)))).length=21:=by native_decide

theorem symmetries : ∀ (s t : Bool) (a l : S),∃ b : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.Bit,∀ i : S,i.val%2=b.val →
    ∃ (h : S), (∀ x,gAt 59 x=K10.Classification.OwnerAnnulus.Fifteen.Ten.raw 59 false h x) ∧
      ((shift t l (oldShell false h 0)=shift s a i ∧ shift t l (oldShell false h 2)=shift s a (i+2)) ∨
       (shift t l (oldShell false h 0)=shift s a (i+2) ∧ shift t l (oldShell false h 2)=shift s a i)):=by native_decide

theorem physical (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (E : Source D Q v)
    (U : Placement (gAt 59) r) (C : Drawing D Q U) (t : Bool) (l : S)
    (order : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (shift t l j)))) : ∃ b,¬Has E.id b:=by
  obtain ⟨b,surv⟩:=symmetries E.pose.1 t E.start l
  refine ⟨b,?_⟩
  rintro ⟨i,ib,leg⟩
  obtain ⟨h,g,p⟩:=surv i ib
  obtain ⟨W,shell,_⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.anew U false h g
  have real:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut.physical_edge M E leg
  simp only [E.shell] at real
  apply spent W M.covering.1 cap
  have site (j) : W.center (inside j)=U.center (inside (oldShell false h j)):=shell j
  simp only [site,order,dist_orient]
  rcases p with p|p
  · simpa only [p.1,p.2] using real
  · rw [p.1,p.2,Geometry.Radial.sqDist_swap];exact real

def Remaining (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : S→Fin n):Prop:=
  ∃ (E : Source D Q v) (idx : Id) (U : Placement (gAt idx) r) (_C : Drawing D Q U),
    price idx=(-1) ∧ (idx=59 → (∃ b,¬Has E.id b) ∧ ¬Both E.id)

theorem original (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (src : Joined D Q v) : Remaining D Q v:=by
  obtain ⟨E,idx,U,C,t,l,fee,order,_⟩:=src
  refine ⟨E,idx,U,C,fee,?_⟩
  intro selected;subst idx
  obtain ⟨b,missing⟩:=physical M cap E U C t l order
  exact ⟨⟨b,missing⟩,fun all=>missing (all b)⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.EvenEar
