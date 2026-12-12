module

public import DiskCovering.N29.Lower.B15.Four.BoundarySlots
public import DiskCovering.N29.Lower.B15.Four.Paired119
public import DiskCovering.N29.Lower.B15.Four.RepairData
meta import DiskCovering.N29.Lower.B15.Four.BoundarySlots
meta import DiskCovering.N29.Lower.B15.Four.Paired119
meta import DiskCovering.N29.Lower.B15.Four.RepairData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
open DiskCovering.N29.Lower.Classification (FaceSet)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open Index.Domain.Witness DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped Classical BigOperators

def face (i : Fin 16) : Finset (Fin 14):=let t:=faces.get i;{t.1,t.2.1,t.2.2}
def disk : FaceSet 14:=Finset.univ.image face
def priced (i : Fin 14) : Bool:=decide (i=10 ∨ i=11 ∨ i=13)
def w (i : Fin 14) : ℤ:=if priced i then 66 else 0
def chargedCorners (i : Fin 16):=(face i).filter (fun u=>priced u=true)
def nb (i : Fin 16):=(boundarySides disk (face i)).card
def roof (i : Fin 16) : ℚ:=
  if (chargedCorners i).card=0 then 13/10+nb i*(2743/5000)
  else if nb i=1 then 249/100
  else if (chargedCorners i).card=1 then 2081/1000 else 2763/1000

theorem row : disk=Index.Supplement.cells 119:=by native_decide
theorem unique : Function.Injective face:=by exact (by native_decide : ∀ i j,face i=face j → i=j)
theorem index (i : Fin 16) : let t:=faces.get i
    t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 ∧
    (chargedCorners i).card≤2 ∧ ((chargedCorners i).Nonempty → nb i≤1) ∧
    (nb i=1 → (chargedCorners i).card≤1):=by
  exact (by native_decide : ∀ i : Fin 16,let t:=faces.get i
    t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 ∧
    (chargedCorners i).card≤2 ∧ ((chargedCorners i).Nonempty → nb i≤1) ∧
    (nb i=1 → (chargedCorners i).card≤1)) i

theorem positive_deep (z : Fin 14) : priced z=true → ∃ j : Fin 4,deepId j=z:=
  (by native_decide : ∀ z : Fin 14,priced z=true → ∃ j : Fin 4,deepId j=z) z

theorem price_id {i : Fin 16} (t : Fin 14→ℝ) :
    (∑ j : Fin 4,(weights.get j:ℝ)/100*(if deepId j∈face i then t (deepId j) else 0))=
      66/100*(∑ z∈chargedCorners i,t z):=by
  fin_cases i <;> norm_num [Fin.sum_univ_succ,weights,deepId,chargedCorners,face,faces,Vector.get,priced,
    Finset.filter_insert,Finset.filter_singleton] <;> ring

theorem sorted (i : Fin 16) : ∃ a b c : Fin 14, face i={a,b,c} ∧ a≠b ∧ a≠c ∧ b≠c ∧
    w a=0 ∧ w b=(if (chargedCorners i).card=2 then 66 else 0) ∧
    w c=(if (chargedCorners i).card=0 then 0 else 66):=by
  exact (by native_decide : ∀ i : Fin 16,∃ a b c : Fin 14, face i={a,b,c} ∧ a≠b ∧ a≠c ∧ b≠c ∧
    w a=0 ∧ w b=(if (chargedCorners i).card=2 then 66 else 0) ∧
    w c=(if (chargedCorners i).card=0 then 0 else 66)) i

theorem one_grid : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 0 66 (simplexCaps.get 1)=true:=by native_decide
theorem two_grid : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 66 66 (simplexCaps.get 2)=true:=by native_decide
theorem budget : (∑ i : Fin 16,roof i)=45681/1250:=by native_decide

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
