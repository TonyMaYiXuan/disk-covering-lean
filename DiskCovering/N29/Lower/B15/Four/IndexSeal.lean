module

public import DiskCovering.N29.Lower.B15.Four.Index
public import DiskCovering.N29.Lower.B15.Four.IndexRead
meta import DiskCovering.N29.Lower.B15.Four.Index
meta import DiskCovering.N29.Lower.B15.Four.IndexRead

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id address)
theorem checked : directoryOK=true:=by native_decide
theorem recovered (i : Id) : address (cells i)=some i ∧ (cells i).card=16:=direct checked
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (address price)
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- The numbered physical chart either yields an exact, positive original
address carrying its four prices or its finite search returns none. -/
def Bound (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (u : Fin m→Fin n):Prop:=
  ∀ sz : m=10,∀ Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q (fun j=>u (finCongr sz.symm j)),
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.«matches» Z.plan.faces=false ∧
    ∀ H : Hit,lookup Z.plan.faces=some H → ∃ B : Reading H.1 D Q,0<H.1.val ∧
      address (cells H.1)=some H.1 ∧ (cells H.1).card=16 ∧
      ∀ j,B.price (B.site (deepId j))=weight H.1 j

theorem bound {u : Fin m→Fin n} (without : m=10 → ¬DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Realizes D Q) : Bound D Q u:=by
  intro sz Z
  refine ⟨DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.other Z (without sz),?_⟩
  intro H h
  obtain ⟨B⟩:=placed Z h
  have direct:=recovered H.1
  exact ⟨B,positive_address B (without sz),direct.1,direct.2,B.bills⟩

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
