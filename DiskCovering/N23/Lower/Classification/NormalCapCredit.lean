module

public import DiskCovering.N23.Lower.Classification.NormalExceptionalBudget

@[expose] public section

/-! Add the resource savings of disjoint sets of original boundary
owners.  An original selected packet occurs in exactly one set when the
sets are disjoint.  Every original responsibility arc is retained.
The statements are algebraic consequences of the actual exceptional
budget, not independent numerical or geometric hypotheses. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

def capCredit (K : Finset (Fin D.B)) : ℝ :=
  (∑ o∈G.exceptionalOwners K,G.ownerCost o)-
    (∑ o∈G.exceptionalOwners K,G.ownerNet (eta : ℝ) o)+
    ((K.card : ℝ)-((G.exceptionalOwners K).card : ℝ))*(gapCap : ℝ)-
      (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)

def ordinaryBudget : ℝ :=
  G.baseCost-1+((D.B : ℝ)-(G.usedOwners.card : ℝ))*(gapCap : ℝ)+2*(eta : ℝ)

theorem cap_credit_budget (K : Finset (Fin D.B)) :
    1≤G.ordinaryBudget-G.capCredit K := by
  have h:=G.exceptional_budget K
  calc
    1≤G.baseCost-(∑ o∈G.exceptionalOwners K,G.ownerCost o)+
        (∑ o∈G.exceptionalOwners K,G.ownerNet (eta : ℝ) o)-1+
        ((D.B : ℝ)-(G.usedOwners.card : ℝ)+((G.exceptionalOwners K).card : ℝ)-
          (K.card : ℝ))*(gapCap : ℝ)+(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+2*(eta : ℝ) := h
    _=G.ordinaryBudget-G.capCredit K := by
      dsimp only [ordinaryBudget,capCredit]
      ring

theorem cap_credit_disjoint_union (K L : Finset (Fin D.B)) (hdis : Disjoint K L) :
    G.capCredit (K∪L)=G.capCredit K+G.capCredit L := by
  have hj : G.exceptionalOwners (K∪L)=G.exceptionalOwners K∪G.exceptionalOwners L := by
    ext o
    simp only [exceptionalOwners,Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨ho,hk | hl⟩
      · exact Or.inl ⟨ho,hk⟩
      · exact Or.inr ⟨ho,hl⟩
    · rintro (⟨ho,hk⟩ | ⟨ho,hl⟩)
      · exact ⟨ho,Or.inl hk⟩
      · exact ⟨ho,Or.inr hl⟩
  have hdj : Disjoint (G.exceptionalOwners K) (G.exceptionalOwners L) := by
    apply Finset.disjoint_left.mpr
    intro o hk hl
    exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp hk).2
      (Finset.mem_inter.mp hl).2
  simp only [capCredit,hj,Finset.sum_union hdis,Finset.sum_union hdj,
    Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hdj,Nat.cast_add]
  ring

theorem two_cap_credit_budget (K L : Finset (Fin D.B)) (hdis : Disjoint K L) :
    1≤G.ordinaryBudget-G.capCredit K-G.capCredit L := by
  have h:=G.cap_credit_budget (K∪L)
  rw [G.cap_credit_disjoint_union K L hdis] at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
