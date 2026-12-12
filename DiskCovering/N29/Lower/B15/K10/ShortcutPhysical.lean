module

public import DiskCovering.N29.Lower.B15.K10.ShortcutForms
public import DiskCovering.N29.Lower.B15.Four.ShortcutGeometry
meta import DiskCovering.N29.Lower.B15.K10.ShortcutForms
meta import DiskCovering.N29.Lower.B15.Four.ShortcutGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.Shortcut
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut (direct hard hops indexed start stride ticket)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory (Source attached)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O area read)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (Drawing all_six deepId exclude outer shellId)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S gAt word)
open Geometry.Rod (orient)
open Geometry.Basic (length)
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {v : S→Fin n}

private def pull (h : S) (x : Fin 14) : Fin 14 :=
  if s : x.val<10 then shellId (oldShell false h ⟨x.val,s⟩) else x

theorem rotated {U : Placement (gAt 59) r} (C : Drawing D Q U) (h : S)
    (g : ∀ i,gAt 59 i=DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.raw 59 false h i) :
    ∃ (W : Placement (gAt 59) r) (F : Drawing D Q W),
      F.reflection=C.reflection ∧ ∀ j,W.center (inside j)=U.center (inside (oldShell false h j)) := by
  obtain ⟨W,ins,out⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.anew U false h g
  let e := Equiv.ofBijective (pull h) ((by native_decide : ∀ j : S,Function.Bijective (pull j)) h)
  let m := e.toEmbedding.trans C.label
  have sh (j : S) : m (shellId j)=C.label (shellId (oldShell false h j)):=by
    simp [m,e,pull,shellId,j.isLt]
  have dp (j : Fin 4) : m (deepId j)=C.label (deepId j):=by simp [m,e,pull,deepId]
  have every : Finset.univ.image m=Q:=by
    rw [←C.all_sites]
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,by simp [m]⟩
  have si (j : S) : W.center (inside j)=U.center (inside (oldShell false h j)):=ins j
  obtain ⟨hb,c,own⟩:=C.owners
  have rule := (by native_decide : ∀ (f : Bool) (c a : O),∃ w : O,∀ i : O,
    (if f then c-oldOwner a false i else c+oldOwner a false i)=(if f then w-i else w+i)) C.reflection c (offset 59 false h)
  obtain ⟨w,wlaw⟩:=rule
  let F : Drawing D Q W :=
    ⟨m,C.reflection,every,fun j=>by rw [si,C.shell,sh],⟨hb,w,fun j=>by
      rw [out]; change U.center (outside _)=_; rw [own,wlaw]⟩,fun j=>(dp j).symm ▸ C.deep j⟩
  exact ⟨W,F,rfl,si⟩

/-- Reorient a retained central disk and its alternating exterior on the same
drawing. The measured distance is between endpoints of the certified original path. -/
theorem retained_impossible (E : Source D Q v) (I : Port.Retained.Disk)
    (selected : E.id=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book.originalId (Port.Retained.oldId I))
    {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2)
    (q14 : Q.card=14) (t : Bool) (l : S)
    (ord : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t l j)))) : False := by
  let B:=attached E (Port.Retained.oldId I) selected
  rcases indexed M E U t C.reflection l ord with ⟨zero,hardId⟩ | ⟨j,pos,path⟩
  · have catalogue : ∀ I : Port.Retained.Disk,hard (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book.originalId (Port.Retained.oldId I)) →
        ∃ k : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.TypeId,Port.Retained.oldId I=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.row k:=by native_decide
    obtain ⟨k,eq⟩:=catalogue I (selected ▸ hardId)
    have exactId : E.id=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book.originalId (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.row k) := by rw [selected,eq]
    let read:=attached E (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.row k) exactId
    obtain ⟨b,f,h,ok,W,F,cells⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.pair q14 read C E.pose.1 t E.start l E.shell ord
    exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.exclude F M cap _ cells (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.all_six _)
  · have choose : ∀ (j : S) (b : Bool),∃ (k : Annulus.Short.Role) (h : S),
        (∀ i,gAt 59 i=DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.raw 59 false h i) ∧ oldShell false h (Annulus.Short.start k)=j ∧
        oldShell false h (Annulus.Short.start k+Annulus.Short.step k)=j+(if b then 2 else 4) ∧
        Annulus.Short.hops k=(if b then 1 else 2):=by native_decide
    obtain ⟨k,h,word,one,two,length⟩:=choose j (direct (ticket E.id))
    obtain ⟨W,F,ref,scale⟩:=rotated C h word
    have sameShift : ∀ (t : Bool) (l h : S),∃ p : S,∀ j : S,
        DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t l (oldShell false h j)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t p j:=by native_decide
    obtain ⟨p,all⟩:=sameShift t l h
    have real (i) : W.center (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient F.reflection (d (v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t p i))):=by
      rw [scale,ord,all,ref]
    obtain ⟨z,terms,⟨rev,a,aligned⟩,legs⟩:=Port.Retained.same_shell I B M E.pose.1 t F.reflection E.start p E.shell (W.center∘inside) real
    have area:=Port.Retained.area_of_rods I z legs
    simp_rw [aligned] at area
    rw [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.polygon_order] at area
    have ports (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) := (terms i) ▸ Port.Retained.upper I i z legs
    apply Annulus.Short.exclude k F M cap area outer ports
    simpa only [scale,one,two,length,stride,hops] using path

end
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.Shortcut
