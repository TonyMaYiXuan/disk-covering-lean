module

public import DiskCovering.N23.Lower.Classification.NormalCapBudget

@[expose] public section

/-! Keep an arbitrary group of original boundary owners as one resource
set. Only selected owners outside it receive the separate slope-one arc
price. Selected owners inside it retain their actual net contribution,
so a joint endpoint theorem may pay for them and the entire original arc
group together. No arc or selected normal/NN packet is counted twice.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

def exceptionalOwners (K : Finset (Fin D.B)) : Finset (Fin D.B):=G.usedOwners∩K
def exceptionalSingles (K : Finset (Fin D.B)) : Finset (Fin D.B):=G.singleOwners∩K
def exceptionalPairs (K : Finset (Fin D.B)) : Finset (Fin D.B):=G.repeatedOwners∩K

theorem exceptional_parts_disjoint (K : Finset (Fin D.B)) :
    Disjoint (G.exceptionalSingles K) (G.exceptionalPairs K) := by
  apply Finset.disjoint_left.mpr
  intro o hs hp
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs).1).2 (Finset.mem_inter.mp hp).1

theorem exceptional_parts_union (K : Finset (Fin D.B)) :
    G.exceptionalSingles K∪G.exceptionalPairs K=G.exceptionalOwners K := by
  ext o
  simp only [exceptionalSingles,exceptionalPairs,exceptionalOwners,singleOwners,
    Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨hu,_⟩,hk⟩ | ⟨hr,hk⟩)
    · exact ⟨hu,hk⟩
    · exact ⟨G.repeated_subset_used hr,hk⟩
  · rintro ⟨hu,hk⟩
    by_cases hr : o∈G.repeatedOwners
    · exact Or.inr ⟨hr,hk⟩
    · exact Or.inl ⟨⟨hu,hr⟩,hk⟩

theorem exceptional_count (K : Finset (Fin D.B)) :
    (G.exceptionalOwners K).card=
      (G.exceptionalSingles K).card+(G.exceptionalPairs K).card := by
  rw [←G.exceptional_parts_union K,Finset.card_union_of_disjoint (G.exceptional_parts_disjoint K)]

theorem exceptional_pairs_le (K : Finset (Fin D.B)) :
    (G.exceptionalPairs K).card≤G.repeatCount :=
  Finset.card_le_card (Finset.inter_subset_left)

theorem exceptional_cost_sum (K : Finset (Fin D.B)) :
    (∑ o∈G.exceptionalOwners K,G.ownerCost o)=
      ((G.exceptionalSingles K).card : ℝ)*(CE : ℝ)+
        ((G.exceptionalPairs K).card : ℝ)*(CH : ℝ) := by
  rw [←G.exceptional_parts_union K,Finset.sum_union (G.exceptional_parts_disjoint K)]
  have hs : (∑ o∈G.exceptionalSingles K,G.ownerCost o)=
      ((G.exceptionalSingles K).card : ℝ)*(CE : ℝ) := by
    calc
      _=∑ _o∈G.exceptionalSingles K,(CE : ℝ) := by
        apply Finset.sum_congr rfl
        intro o ho
        exact ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_inter.mp ho).1).2
      _=_ := by simp [nsmul_eq_mul]
  have hp : (∑ o∈G.exceptionalPairs K,G.ownerCost o)=
      ((G.exceptionalPairs K).card : ℝ)*(CH : ℝ) := by
    calc
      _=∑ _o∈G.exceptionalPairs K,(CH : ℝ) := by
        apply Finset.sum_congr rfl
        intro o ho
        exact ite_eq_left (Finset.mem_inter.mp ho).1
      _=_ := by simp [nsmul_eq_mul]
  rw [hs,hp]

theorem exceptional_zero_net (K : Finset (Fin D.B)) :
    (∑ o∈G.exceptionalOwners K,G.ownerNet (eta : ℝ) o)≤
      ((G.exceptionalSingles K).card : ℝ)*(21/200)+
        ((G.exceptionalPairs K).card : ℝ)*(137/1000) := by
  rw [←G.exceptional_parts_union K,Finset.sum_union (G.exceptional_parts_disjoint K)]
  have hs : (∑ o∈G.exceptionalSingles K,G.ownerNet (eta : ℝ) o)≤
      ((G.exceptionalSingles K).card : ℝ)*(21/200) := by
    calc
      _≤∑ _o∈G.exceptionalSingles K,(21/200 : ℝ) := by
        apply Finset.sum_le_sum
        intro o ho
        let p : G.SingleOwner:=⟨o,(Finset.mem_inter.mp ho).1⟩
        rw [show G.ownerNet (eta : ℝ) o=G.singleNet (eta : ℝ) p from G.ownerNet_single _ p]
        exact G.single_zero_price p
      _=_ := by simp [nsmul_eq_mul]
  have hp : (∑ o∈G.exceptionalPairs K,G.ownerNet (eta : ℝ) o)≤
      ((G.exceptionalPairs K).card : ℝ)*(137/1000) := by
    calc
      _≤∑ _o∈G.exceptionalPairs K,(137/1000 : ℝ) := by
        apply Finset.sum_le_sum
        intro o ho
        let p : G.PairOwner:=⟨o,(Finset.mem_inter.mp ho).1⟩
        rw [show G.ownerNet (eta : ℝ) o=G.pairNet (eta : ℝ) p from G.ownerNet_pair _ p]
        exact G.pair_zero_price p
      _=_ := by simp [nsmul_eq_mul]
  exact add_le_add hs hp

/-- The exceptional net sum and the whole original K-arc sum are kept
separate in the statement so a genuine joint estimate can consume their
sum. Their physical labels are fixed by the original selected-owner set.
-/
theorem exceptional_budget (K : Finset (Fin D.B)) :
    1≤G.baseCost-(∑ o∈G.exceptionalOwners K,G.ownerCost o)+
      (∑ o∈G.exceptionalOwners K,G.ownerNet (eta : ℝ) o)-1+
      ((D.B : ℝ)-(G.usedOwners.card : ℝ)+((G.exceptionalOwners K).card : ℝ)-
        (K.card : ℝ))*(gapCap : ℝ)+(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+2*(eta : ℝ) := by
  let T:=G.usedOwners\K
  let J:=G.exceptionalOwners K
  have hdis : Disjoint T K := by
    apply Finset.disjoint_left.mpr
    intro o ho hk
    exact (Finset.mem_sdiff.mp ho).2 hk
  have hTJ : Disjoint T J := by
    apply Finset.disjoint_left.mpr
    intro o ho hj
    exact (Finset.mem_sdiff.mp ho).2 (Finset.mem_inter.mp hj).2
  have hparts : T∪J=G.usedOwners := by
    ext o
    simp only [T,J,exceptionalOwners,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · intro h
      exact h.elim And.left And.left
    · intro ho
      by_cases hk : o ∈ K
      · exact Or.inr ⟨ho,hk⟩
      · exact Or.inl ⟨ho,hk⟩
  have hsum (w : Fin D.B→ℝ) : (∑ o∈G.usedOwners,w o)=(∑ o∈T,w o)+(∑ o∈J,w o) := by
    rw [←hparts,Finset.sum_union hTJ]
  have hc : T.card+J.card=G.usedOwners.card := by
    rw [←Finset.card_union_of_disjoint hTJ,hparts]
  have hcR : (T.card : ℝ)+(J.card : ℝ)=(G.usedOwners.card : ℝ) := by exact_mod_cast hc
  have hcard : (T.card : ℝ)=(G.usedOwners.card : ℝ)-(J.card : ℝ) := by linarith only [hcR]
  have hn:=G.owner_net_lower
  rw [hsum] at hn
  have hcost:=hsum G.ownerCost
  rw [G.ownerCost_sum] at hcost
  have hp:=Finset.sum_le_sum (s:=T)
    (fun o ho=>G.owner_net_price o (Finset.mem_sdiff.mp ho).1)
  rw [Finset.sum_sub_distrib] at hp
  have ha:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D T K hdis
  rw [hcard] at ha
  change 1≤G.baseCost-(∑ o∈J,G.ownerCost o)+(∑ o∈J,G.ownerNet (eta : ℝ) o)-1+
    ((D.B : ℝ)-(G.usedOwners.card : ℝ)+(J.card : ℝ)-(K.card : ℝ))*(gapCap : ℝ)+
      (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+2*(eta : ℝ)
  linarith only [hn,hcost,hp,ha]

theorem exceptional_zero_budget (K : Finset (Fin D.B)) {β : ℝ}
    (harc : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤β) :
    1≤((Fintype.card G.SingleOwner : ℝ)-((G.exceptionalSingles K).card : ℝ))*(CE : ℝ)+
      ((Fintype.card G.PairOwner : ℝ)-((G.exceptionalPairs K).card : ℝ))*(CH : ℝ)+
      ((G.exceptionalSingles K).card : ℝ)*(21/200)+
      ((G.exceptionalPairs K).card : ℝ)*(137/1000)-1+
      ((D.B : ℝ)-(G.usedOwners.card : ℝ)+((G.exceptionalSingles K).card : ℝ)+
        ((G.exceptionalPairs K).card : ℝ)-(K.card : ℝ))*(gapCap : ℝ)+β+2*(eta : ℝ) := by
  have h:=G.exceptional_budget K
  have hz:=G.exceptional_zero_net K
  rw [G.exceptional_cost_sum,G.exceptional_count,Nat.cast_add] at h
  dsimp only [baseCost] at h
  linarith only [h,hz,harc]

theorem exceptional_joint_budget (K : Finset (Fin D.B)) {β : ℝ}
    (hjoint : (∑ o∈G.exceptionalOwners K,G.ownerNet (eta : ℝ) o)+
      (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<β) :
    1<G.baseCost-(∑ o∈G.exceptionalOwners K,G.ownerCost o)-1+
      ((D.B : ℝ)-(G.usedOwners.card : ℝ)+((G.exceptionalOwners K).card : ℝ)-
        (K.card : ℝ))*(gapCap : ℝ)+β+2*(eta : ℝ) := by
  have h:=G.exceptional_budget K
  linarith only [h,hjoint]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
