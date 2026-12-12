module

public import DiskCovering.N29.Lower.B15.K10.DiamondExit
public import DiskCovering.N29.Lower.B15.K10.ExtendedPortPhysical
meta import DiskCovering.N29.Lower.B15.K10.DiamondExit
meta import DiskCovering.N29.Lower.B15.K10.ExtendedPortPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.Shortcut
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut (direct hard hops indexed start stride ticket)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory (Source)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (area)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (Drawing exclude faces graph outer)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S address gAt price word)
open Geometry.Basic (length)
open Geometry.Rod (orient)
open Residual.Twelve.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {v : S→Fin n}

private theorem extended_alternating (E : Source D Q v) (I : Port.Extended.Disk)
    (selected : E.id=Port.Extended.address I)
    {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2)
    (q14 : Q.card=14) (t : Bool) (l : S)
    (ord : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t l j)))) : False := by
  let B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph (Port.Extended.address I)) :=
    ⟨E.physical,E.deep,by rw [←selected];exact E.faces⟩
  rcases indexed M E U t C.reflection l ord with ⟨zero,hardId⟩ | ⟨j,pos,path⟩
  · have which : ∀ I : Port.Extended.Disk,hard (Port.Extended.address I) →
        (Port.Extended.address I).val=6488 ∨ (Port.Extended.address I).val=6489 := by native_decide
    have id := which I (selected ▸ hardId)
    rw [←selected] at id
    exact DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.LastDiamond.original E id C M cap q14 t l ord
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
    obtain ⟨z,terms,⟨rev,a,aligned⟩,legs⟩:=Port.Extended.same_shell I B M E.pose.1 t F.reflection E.start p E.shell (W.center∘inside) real
    have area:=Port.Extended.area_of_rods I z legs
    simp_rw [aligned] at area
    rw [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.polygon_order] at area
    have ports (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) := (terms i) ▸ Port.Extended.upper I i z legs
    apply Annulus.Short.exclude k F M cap area outer ports
    simpa only [scale,one,two,length,stride,hops] using path

theorem extended_impossible (E : Source D Q v) (I : Port.Extended.Disk) (selected : E.id=Port.Extended.address I)
    {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) (discount : price idx=(-1))
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2)
    (q14 : Q.card=14) (t : Bool) (l : S)
    (ord : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t l j)))) : False := by
  rcases DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.retained_address idx discount with alt|⟨k,which⟩
  · subst idx
    exact extended_alternating E I selected C M cap outer q14 t l ord
  · subst idx
    let B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph (Port.Extended.address I)) :=
      ⟨E.physical,E.deep,by rw [←selected];exact E.faces⟩
    obtain ⟨area,pay⟩:=Port.Extended.invoice I M B (U.center∘inside) E.pose.1 t C.reflection E.start l E.shell ord
    exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.paid_exclude k C M cap outer area (fun _=>pay k) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.allBoundary k) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.all_non_alternating k)

end
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.Shortcut
