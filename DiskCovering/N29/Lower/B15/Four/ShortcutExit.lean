module

public import DiskCovering.N29.Lower.B15.K10.ShortcutPhysical
meta import DiskCovering.N29.Lower.B15.K10.ShortcutPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut
open K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.Shortcut (retained_impossible)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside oldShell raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open Geometry.Rod (orient)
open Fin.NatCast
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v : S→Fin n}

def Cases (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : S→Fin n) : Prop:=
  ∃ (E : Source D Q v) (idx : Id) (U : Placement (gAt idx) r) (_C : Drawing D Q U),
    price idx=(-1) ∧ (∀ I : K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Disk, E.id≠Tariff.Mask.Book.originalId (K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.oldId I)) ∧
    ((ticket E.id=0 ∧ hard E.id ∧
      E.id≠Tariff.Mask.Book.originalId 6131 ∧
      (∀ k,E.id=Tariff.Mask.Book.originalId (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.row k) → idx≠59)) ∨
     ∃ j : S,let c:=ticket E.id
       0<c ∧ sqDist (U.center (inside j)) (U.center (inside (j+stride c)))≤(2*(hops c:ℝ)*r)^2 ∧
       (idx=59 → ∃ (b : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.Bit) (h : S) (W : Placement (gAt 59) r),
         (∀ a,W.center (inside a)=U.center (inside (oldShell false h a))) ∧
         sqDist (W.center (inside (b.val:S))) (W.center (inside ((b.val:S)+stride c)))≤(2*(hops c:ℝ)*r)^2))

theorem at_parity (U : Placement (gAt 59) r) (j d : S) :
    ∃ (b : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.Bit) (h : S) (W : Placement (gAt 59) r),
      (∀ i,W.center (inside i)=U.center (inside (oldShell false h i))) ∧
      W.center (inside (b.val:S))=U.center (inside j) ∧
      W.center (inside ((b.val:S)+d))=U.center (inside (j+d)):=by
  have reg : ∀ j d : S,∃ (b : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.Bit) (h : S),
      (∀ i,gAt 59 i=K10.Classification.OwnerAnnulus.Fifteen.Ten.raw 59 false h i) ∧ oldShell false h (b.val:S)=j ∧
      oldShell false h ((b.val:S)+d)=j+d:=by native_decide
  obtain ⟨b,h,g,left,right⟩:=reg j d
  obtain ⟨W,shell,_⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.anew U false h g
  refine ⟨b,h,W,?_,?_,?_⟩
  · exact fun i=>by simpa [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient] using shell i
  · rw [shell,left];rfl
  · rw [shell,right];rfl

theorem route (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2)
    (q14 : Q.card=14) (src : Joined D Q v) : Cases D Q v:=by
  obtain ⟨E,idx,U,C,t,l,fee,positions,ports,odd,no6131,retained⟩:=src
  refine ⟨E,idx,U,C,fee,?_,?_⟩
  · intro I eq
    have ident:=retained I eq
    subst idx
    exact retained_impossible E I eq C M cap outer q14 t l positions
  rcases indexed M E U t C.reflection l positions with h|⟨j,p,cost⟩
  · refine Or.inl ⟨h.1,h.2,no6131,?_⟩
    exact odd
  · refine Or.inr ⟨j,p,cost,?_⟩
    intro id;subst idx
    obtain ⟨b,h,W,w,left,right⟩:=at_parity U j (stride (ticket E.id))
    exact ⟨b,h,W,w,by rw [left,right];exact cost⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut
