module

public import DiskCovering.N29.Lower.B15.Four.Add300Network

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Add300
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open Geometry.Rod (orient)
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v : S→Fin n}

theorem true_offset (q14 : Q.card=14) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (E : Source D Q v) (id : E.id.val=6488) {U : Placement (gAt 59) r} (C : Drawing D Q U)
    (t : Bool) (a : S) (order : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (Port.Align.shift t a j)))) :
    ∃ f h,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.scan E.pose.1 t E.start a f h 1=true:=by
  obtain ⟨b,f,h,scan,W,F,label⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.chart q14 E.physical E.outer E.deep C E.pose.1 t E.start a E.shell order
  have nonzero : b≠0:=by
    intro zero;subst b
    apply exclude F M cap
    intro j inside'
    have eq : E.id=(6488:Index.Domain.Witness.Entry):=Fin.ext id
    have which : Index.Domain.Witness.graph E.id=Index.Supplement.cells 300:=by rw [eq];rfl
    have witness:=Finset.mem_image_of_mem (fun x : Finset (Fin 14)=>x.image E.physical) ((atlas j).2 inside')
    rw [←which,E.faces] at witness
    rw [Finset.image_image] at witness
    have align : (fun k=>F.label (coreAt k)) = (⇑E.physical ∘ fun k=>DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.back 0 (coreAt k)) :=
      funext (fun k=>congrArg (fun e : Fin 14 ↪ Fin n=>e (coreAt k)) label)
    rw [align]
    exact witness
  have one : b=1:=Fin.ext (by have:=b.isLt;have z : b.val≠0:=fun q=>nonzero (Fin.ext q);omega)
  exact ⟨f,h,one ▸ scan⟩

def Paid (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : S→Fin n) : Prop:=
  ∃ (E : Source D Q v) (idx : Id) (U : Placement (gAt idx) r) (C : Drawing D Q U) (t : Bool) (a : S),
    price idx=(-1) ∧ (∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (Port.Align.shift t a j)))) ∧
      (E.id.val=6488 → idx=59 → ∃ f h,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.scan E.pose.1 t E.start a f h 1=true)

theorem original (q14 : Q.card=14) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (H : Joined D Q v) : Paid D Q v:=by
  obtain ⟨E,idx,U,C,t,a,fee,order,_⟩:=H
  refine ⟨E,idx,U,C,t,a,fee,order,?_⟩
  intro row which
  subst idx
  exact true_offset q14 M cap E row C t a order

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Add300
