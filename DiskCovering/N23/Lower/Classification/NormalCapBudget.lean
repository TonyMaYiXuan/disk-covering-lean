module

public import DiskCovering.N23.Lower.Classification.NormalOwnerGrouping
public import DiskCovering.N23.Lower.Geometry.NNZeroArcPrice

@[expose] public section

/-! Compress a true three-owner outer cap while retaining every original
arc. At most one selected physical owner lies in the cap. If such an
owner exists, its one net capacity is paid by the uniform zero-arc bound;
all other selected owners retain their common slope-one price. This
handles normal and repeated-normal owners separately and is independent
of the boundary size, normal-face count and number of repeated owners.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem disjoint_arc_lower (T K : Finset (Fin D.B)) (hdis : Disjoint T K) :
    1-((D.B : ℝ)-(T.card : ℝ)-(K.card : ℝ))*(gapCap : ℝ)-
        (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤∑ o∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  have htotal : (∑ o : Fin D.B,ownerDeficit D o)=(D.B : ℝ)*(gapCap : ℝ)-1 := by
    simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (T∪K))
    (fun o _ _=>ownerDeficit_nonneg D o)
  rw [Finset.sum_union hdis,htotal] at h
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

namespace Data
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : Data D S)

def ownerNet (η : ℝ) (o : Fin D.B) : ℝ:=
  if hr : o∈G.repeatedOwners then G.pairNet η ⟨o,hr⟩
  else if hs : o∈G.singleOwners then G.singleNet η ⟨o,hs⟩ else 0

def ownerCost (o : Fin D.B) : ℝ:=if o∈G.repeatedOwners then (CH : ℝ) else (CE : ℝ)

def baseCost : ℝ:=
  (Fintype.card G.SingleOwner : ℝ)*(CE : ℝ)+(Fintype.card G.PairOwner : ℝ)*(CH : ℝ)

theorem ownerNet_single (η : ℝ) (o : G.SingleOwner) :
    G.ownerNet η o.val=G.singleNet η o := by
  simp only [ownerNet,dite_eq_right (Finset.mem_sdiff.mp o.property).2,dite_eq_left o.property]

theorem ownerNet_pair (η : ℝ) (o : G.PairOwner) :
    G.ownerNet η o.val=G.pairNet η o := by
  simp only [ownerNet,dite_eq_left o.property]

theorem owner_net_sum (η : ℝ) :
    (∑ o∈G.usedOwners,G.ownerNet η o)=
      (∑ o : G.SingleOwner,G.singleNet η o)+(∑ o : G.PairOwner,G.pairNet η o) := by
  have h:=G.owner_sum (G.ownerNet η)
  simp_rw [G.ownerNet_single,G.ownerNet_pair] at h
  exact h.symm

theorem owner_net_lower : 1-2*(eta : ℝ)≤∑ o∈G.usedOwners,G.ownerNet (eta : ℝ) o := by
  rw [G.owner_net_sum]
  exact G.net_lower (by norm_num [eta])

theorem ownerCost_sum : (∑ o∈G.usedOwners,G.ownerCost o)=G.baseCost := by
  have h:=G.owner_sum G.ownerCost
  have hs (o : G.SingleOwner) : G.ownerCost o.val=(CE : ℝ) := by
    simp only [ownerCost,ite_eq_right (Finset.mem_sdiff.mp o.property).2]
  have hp (o : G.PairOwner) : G.ownerCost o.val=(CH : ℝ) := by
    simp only [ownerCost,ite_eq_left o.property]
  simp_rw [hs,hp] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h.symm

theorem owner_net_price (o : Fin D.B) (ho : o∈G.usedOwners) :
    G.ownerNet (eta : ℝ) o≤G.ownerCost o-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  by_cases hr : o∈G.repeatedOwners
  · let p : G.PairOwner:=⟨o,hr⟩
    rw [show G.ownerNet (eta : ℝ) o=G.pairNet (eta : ℝ) p from G.ownerNet_pair _ p]
    simpa only [ownerCost,ite_eq_left hr] using G.pair_net_price p
  · let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,hr⟩⟩
    rw [show G.ownerNet (eta : ℝ) o=G.singleNet (eta : ℝ) p from G.ownerNet_single _ p]
    simpa only [ownerCost,ite_eq_right hr] using G.single_net_price p

theorem single_zero_price (o : G.SingleOwner) : G.singleNet (eta : ℝ) o≤21/200 := by
  have ht:=edgeTurn_le_edgeView D S (G.single o).val
  have hc:=normal_capacity D S (G.single o)
  let a:=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S (G.single o).val (G.single o).property))
  have hz:=DiskCovering.N23.Lower.Geometry.NNZeroArcPrice.ordinary_zero_arc_bound
    (D.physical_arc (D.supportOwner (normalIndex D S (G.single o).val (G.single o).property)))
    (edgePhase_mem D S (G.single o).val)
  change edgeView D S (G.single o).val≤E U a (edgePhase D S (G.single o).val) at hc
  change E U a (edgePhase D S (G.single o).val)-
    (23/100 : ℝ)*edgePhase D S (G.single o).val≤21/200 at hz
  unfold singleNet
  norm_num only [eta,Rat.cast_div,Rat.cast_ofNat] at *
  linarith only [ht,hc,hz]

theorem pair_zero_price (o : G.PairOwner) : G.pairNet (eta : ℝ) o≤137/1000 := by
  have hg:=(G.pair o).geometric_net_bound
    (show (0 : ℝ)≤(eta : ℝ) by norm_num [eta])
  have hz:=DiskCovering.N23.Lower.Geometry.NNZeroArcPrice.repeated_zero_arc_bound
    (G.pair o).physical_arc (G.pair o).delta_mem
  unfold pairNet
  norm_num only [eta,Rat.cast_div,Rat.cast_ofNat] at *
  linarith only [hg,hz]

def emptyCapBudget (β : ℝ) : ℝ:=G.baseCost-1+
  ((D.B : ℝ)-(G.usedOwners.card : ℝ)-3)*(gapCap : ℝ)+β+2*(eta : ℝ)

def singleCapBudget (β : ℝ) : ℝ:=G.baseCost-(CE : ℝ)+21/200-1+
  ((D.B : ℝ)-(G.usedOwners.card : ℝ)-2)*(gapCap : ℝ)+β+2*(eta : ℝ)

def pairCapBudget (β : ℝ) : ℝ:=G.baseCost-(CH : ℝ)+137/1000-1+
  ((D.B : ℝ)-(G.usedOwners.card : ℝ)-2)*(gapCap : ℝ)+β+2*(eta : ℝ)

theorem empty_cap_budget (K : Finset (Fin D.B)) (hk : K.card=3)
    (hdis : Disjoint G.usedOwners K) {β : ℝ} (hβ : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤β) :
    1≤G.emptyCapBudget β := by
  have hn:=G.owner_net_lower
  have hp:=Finset.sum_le_sum (fun o ho=>G.owner_net_price o ho)
  change (∑ o∈G.usedOwners,G.ownerNet (eta : ℝ) o)≤
    ∑ o∈G.usedOwners,(G.ownerCost o-(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) at hp
  rw [Finset.sum_sub_distrib,G.ownerCost_sum] at hp
  have ha:=disjoint_arc_lower D G.usedOwners K hdis
  rw [hk] at ha
  norm_num only [Nat.cast_ofNat] at ha
  unfold emptyCapBudget
  linarith only [hn,hp,ha,hβ]

theorem selected_cap_budget (K : Finset (Fin D.B)) (hk : K.card=3)
    {o : Fin D.B} (ho : o∈G.usedOwners) (hinter : G.usedOwners∩K={o})
    {β c₀ : ℝ} (hβ : (∑ a∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) a)≤β)
    (hzero : G.ownerNet (eta : ℝ) o≤c₀) :
    1≤G.baseCost-G.ownerCost o+c₀-1+
      ((D.B : ℝ)-(G.usedOwners.card : ℝ)-2)*(gapCap : ℝ)+β+2*(eta : ℝ) := by
  have hdis : Disjoint (G.usedOwners.erase o) K := by
    apply Finset.disjoint_left.mpr
    intro a ha hak
    have ham : a∈G.usedOwners∩K:=Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ha).2,hak⟩
    rw [hinter] at ham
    exact (Finset.mem_erase.mp ha).1 (Finset.mem_singleton.mp ham)
  have hn:=G.owner_net_lower
  have hnSplit:=Finset.sum_erase_add G.usedOwners (G.ownerNet (eta : ℝ)) ho
  have hcSplit:=Finset.sum_erase_add G.usedOwners G.ownerCost ho
  rw [G.ownerCost_sum] at hcSplit
  have hp:=Finset.sum_le_sum (s:=G.usedOwners.erase o)
    (fun a ha=>G.owner_net_price a (Finset.mem_erase.mp ha).2)
  rw [Finset.sum_sub_distrib] at hp
  have ha:=disjoint_arc_lower D (G.usedOwners.erase o) K hdis
  have hcard : ((G.usedOwners.erase o).card : ℝ)+1=(G.usedOwners.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one ho
  have hcard' : ((G.usedOwners.erase o).card : ℝ)=(G.usedOwners.card : ℝ)-1 := by
    linarith only [hcard]
  rw [hcard',hk] at ha
  norm_num only [Nat.cast_ofNat] at ha
  linarith only [hn,hnSplit,hcSplit,hp,ha,hβ,hzero]

/-- Three actual alternatives, depending on which physical owner of the
cap, if any, is selected. No intersection assumption is dropped. -/
theorem cap_budget_cases (K : Finset (Fin D.B)) (hk : K.card=3)
    (hinter : (G.usedOwners∩K).card≤1)
    {β : ℝ} (hβ : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤β) :
    1≤G.emptyCapBudget β ∨ 1≤G.singleCapBudget β ∨ 1≤G.pairCapBudget β := by
  by_cases hzero : (G.usedOwners∩K).card=0
  · left
    apply G.empty_cap_budget K hk _ hβ
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
  · have hone : (G.usedOwners∩K).card=1:=by omega
    obtain ⟨o,ho⟩:=Finset.card_eq_one.mp hone
    have hou : o∈G.usedOwners :=
      (Finset.mem_inter.mp (show o∈G.usedOwners∩K by rw [ho];simp)).1
    by_cases hr : o∈G.repeatedOwners
    · right;right
      let p : G.PairOwner:=⟨o,hr⟩
      have hz : G.ownerNet (eta : ℝ) o≤137/1000 := by
        rw [show G.ownerNet (eta : ℝ) o=G.pairNet (eta : ℝ) p from G.ownerNet_pair _ p]
        exact G.pair_zero_price p
      have h:=G.selected_cap_budget K hk hou ho hβ hz
      simpa only [pairCapBudget,ownerCost,ite_eq_left hr] using h
    · right;left
      let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨hou,hr⟩⟩
      have hz : G.ownerNet (eta : ℝ) o≤21/200 := by
        rw [show G.ownerNet (eta : ℝ) o=G.singleNet (eta : ℝ) p from G.ownerNet_single _ p]
        exact G.single_zero_price p
      have h:=G.selected_cap_budget K hk hou ho hβ hz
      simpa only [singleCapBudget,ownerCost,ite_eq_right hr] using h

end Data

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping
