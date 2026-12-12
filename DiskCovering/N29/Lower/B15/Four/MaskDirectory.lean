module

public import DiskCovering.N29.Lower.B15.Four.MaskBook
meta import DiskCovering.N29.Lower.B15.Four.MaskBook

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading active)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (centers)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id)
open Index.Domain.Witness
/- Replay graph incidence counts and integer/rational additions in thirteen
address bands. All angular and fixed-chord roots are shared. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem bands : ∀ k : Fin 13,part k=true:=by native_decide

theorem witnessed_all (i : Row) (active : code i≠0) : accepts (shape i) (centers (code i))=true:=by
  let k : Fin 13:=⟨i.val/512,by have:=i.isLt;omega⟩
  exact witnessed (from_part (bands k) rfl) active

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def Remaining (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop:=
  (∀ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q → code (originalId i)=0) ∧
  (∀ i : Index.Supplement.Slot,Supplemental i D Q → code (supplementaryId i)=0)

theorem survivors (trueGeometry : Constraints D Q) : Remaining D Q:=by
  constructor
  · intro i B
    by_contra active
    have witnessed:=witnessed_all _ active
    have source : shape (originalId i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.cells i:=by simp [shape,originalId,i.isLt]
    rw [source,trueGeometry.1 i B] at witnessed
    contradiction
  · intro i B
    by_contra active
    have witnessed:=witnessed_all _ active
    have source : shape (supplementaryId i)=Index.Supplement.cells i:=by
      have large : ¬6188+i.val<6188:=by omega
      simp [shape,supplementaryId,large]
    rw [source,trueGeometry.2 i B] at witnessed
    contradiction

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book
