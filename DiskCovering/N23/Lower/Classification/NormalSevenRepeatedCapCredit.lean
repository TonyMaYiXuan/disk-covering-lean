module

public import DiskCovering.N23.Lower.Classification.NormalSevenCapCredit
public import DiskCovering.N23.Lower.Geometry.OneCapPriceInput
public import DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceInput

@[expose] public section

/-! Uniform cap savings for ordinary and repeated physical supporters at
eta=1/8.  NN retains its two original phases through NormalPair.  Two
simple margins suffice for every owner: cost-net >= 717/20000 at zero arc,
and net+endpointAllowance-cost <= 2619/100000. NN is better than N in both
margins, so no five-way N/NN endpoint catalogue is necessary. The actual
short cap has zero, one or two selected endpoints, never its original tip.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

def sevenMixedCost (o : Fin D.B) : ℝ :=
  if o∈G.repeatedOwners then 43/200 else 3317/20000

def sevenMixedBaseCost : ℝ :=
  (Fintype.card G.SingleOwner : ℝ)*(3317/20000)+
    (Fintype.card G.PairOwner : ℝ)*(43/200)

theorem seven_mixed_cost_sum :
    (∑ o∈G.usedOwners,G.sevenMixedCost o)=G.sevenMixedBaseCost := by
  have h:=G.owner_sum G.sevenMixedCost
  have hs (o : G.SingleOwner) : G.sevenMixedCost o.val=(3317/20000 : ℝ) :=
    ite_eq_right (Finset.mem_sdiff.mp o.property).2
  have hp (o : G.PairOwner) : G.sevenMixedCost o.val=(43/200 : ℝ) := ite_eq_left o.property
  simp_rw [hs,hp] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h.symm

theorem seven_mixed_owner_price (o : Fin D.B) (ho : o∈G.usedOwners) :
    G.ownerNet (1/8 : ℝ) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o≤G.sevenMixedCost o := by
  by_cases hr : o∈G.repeatedOwners
  · let p : G.PairOwner:=⟨o,hr⟩
    rw [show G.ownerNet (1/8 : ℝ) o=G.pairNet (1/8 : ℝ) p from G.ownerNet_pair _ p]
    have hg:=(G.pair p).geometric_net_bound (show (0 : ℝ)≤1/8 by norm_num)
    have hp:=DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceInput.ordinary_bound
      (G.pair p).physical_arc (G.pair p).delta_mem
    rw [G.pair_arc] at hg hp
    unfold pairNet
    simp only [sevenMixedCost,ite_eq_left hr]
    linarith only [hg,hp]
  · let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,hr⟩⟩
    rw [show G.ownerNet (1/8 : ℝ) o=G.singleNet (1/8 : ℝ) p from G.ownerNet_single _ p]
    have ht:=edgeTurn_le_edgeView D S (G.single p).val
    have hc:=normal_capacity D S (G.single p)
    have ho' : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=o :=
      G.single_owner p
    rw [ho'] at hc
    have hp:=DiskCovering.N23.Lower.Geometry.OneCapPriceInput.ordinary_bound
      (D.physical_arc o) (edgePhase_mem D S (G.single p).val)
    change edgeView D S (G.single p).val≤E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
      (edgePhase D S (G.single p).val) at hc
    unfold singleNet
    simp only [sevenMixedCost,ite_eq_right hr]
    linarith only [ht,hc,hp]

/-- N has margin .03585 and NN margin .04, so the ordinary margin is
valid for both physical packet types without forgetting a phase. -/
theorem seven_mixed_zero_margin (o : Fin D.B) (ho : o∈G.usedOwners) :
    G.ownerNet (1/8 : ℝ) o≤G.sevenMixedCost o-717/20000 := by
  by_cases hr : o∈G.repeatedOwners
  · let p : G.PairOwner:=⟨o,hr⟩
    rw [show G.ownerNet (1/8 : ℝ) o=G.pairNet (1/8 : ℝ) p from G.ownerNet_pair _ p]
    have hg:=(G.pair p).geometric_net_bound (show (0 : ℝ)≤1/8 by norm_num)
    have hp:=DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceInput.zero_bound
      (G.pair p).physical_arc (G.pair p).delta_mem
    unfold pairNet
    simp only [sevenMixedCost,ite_eq_left hr]
    linarith only [hg,hp]
  · let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,hr⟩⟩
    rw [show G.ownerNet (1/8 : ℝ) o=G.singleNet (1/8 : ℝ) p from G.ownerNet_single _ p]
    have ht:=edgeTurn_le_edgeView D S (G.single p).val
    have hc:=normal_capacity D S (G.single p)
    have ho' : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=o :=
      G.single_owner p
    rw [ho'] at hc
    have hp:=DiskCovering.N23.Lower.Geometry.SevenWheelPriceInput.zero_bound
      (D.physical_arc o) (edgePhase_mem D S (G.single p).val)
    change edgeView D S (G.single p).val≤E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
      (edgePhase D S (G.single p).val) at hc
    unfold singleNet
    simp only [sevenMixedCost,ite_eq_right hr]
    linarith only [ht,hc,hp]

/-- The endpoint deficit of NN is .0213, smaller than N's .02619. Both
are evaluated at the same original owner's complete circle footprint. -/
theorem seven_mixed_endpoint_margin (o : Fin D.B) (ho : o∈G.usedOwners) :
    G.ownerNet (1/8 : ℝ) o+D.ownerEndpointAllowance o≤G.sevenMixedCost o+2619/100000 := by
  by_cases hr : o∈G.repeatedOwners
  · let p : G.PairOwner:=⟨o,hr⟩
    rw [show G.ownerNet (1/8 : ℝ) o=G.pairNet (1/8 : ℝ) p from G.ownerNet_pair _ p]
    have hg:=(G.pair p).full_footprint_net_bound (show (0 : ℝ)≤1/8 by norm_num)
    have hp:=DiskCovering.N23.Lower.Geometry.SevenWheelRepeatedPriceInput.endpoint_bound
      (D.ownerFootprint_physical (G.pair p).owner) (G.pair p).delta_mem
    rw [G.pair_owner] at hg hp
    dsimp only [ownerEndpointAllowance,ownerFootprint,
      DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] at hg hp ⊢
    unfold pairNet
    simp only [sevenMixedCost,ite_eq_left hr]
    linarith only [hg,hp]
  · let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,hr⟩⟩
    rw [show G.ownerNet (1/8 : ℝ) o=G.singleNet (1/8 : ℝ) p from G.ownerNet_single _ p]
    have ht:=edgeTurn_le_edgeView D S (G.single p).val
    have hc:=normal_full_footprint_capacity D S (G.single p)
    have ho' : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=o :=
      G.single_owner p
    rw [ho'] at hc
    have hp:=DiskCovering.N23.Lower.Geometry.SevenWheelPriceInput.endpoint_bound
      (D.ownerFootprint_physical o) (edgePhase_mem D S (G.single p).val)
    dsimp only [ownerEndpointAllowance,ownerFootprint,
      DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] at hc hp ⊢
    unfold singleNet
    simp only [sevenMixedCost,ite_eq_right hr]
    linarith only [ht,hc,hp]

def sevenMixedCredit (K : Finset (Fin D.B)) : ℝ :=
  (∑ o∈G.exceptionalOwners K,G.sevenMixedCost o)-
    (∑ o∈G.exceptionalOwners K,G.ownerNet (1/8 : ℝ) o)+
    ((K.card : ℝ)-((G.exceptionalOwners K).card : ℝ))*(gapCap : ℝ)-
      (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)

def sevenMixedBudget : ℝ :=
  G.sevenMixedBaseCost-1+((D.B : ℝ)-(G.usedOwners.card : ℝ))*(gapCap : ℝ)+1/4

theorem seven_mixed_credit_budget (K : Finset (Fin D.B)) :
    1≤G.sevenMixedBudget-G.sevenMixedCredit K := by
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
    · intro h
      by_cases hK : o ∈ K
      · exact Or.inr ⟨h,hK⟩
      · exact Or.inl ⟨h,hK⟩
  have hsum : (∑ o∈G.usedOwners,G.ownerNet (1/8 : ℝ) o)=
      (∑ o∈T,G.ownerNet (1/8 : ℝ) o)+(∑ o∈J,G.ownerNet (1/8 : ℝ) o) := by
    rw [←hparts,Finset.sum_union hTJ]
  have hcost : G.sevenMixedBaseCost=
      (∑ o∈T,G.sevenMixedCost o)+(∑ o∈J,G.sevenMixedCost o) := by
    rw [←G.seven_mixed_cost_sum,←hparts,Finset.sum_union hTJ]
  have hc : T.card+J.card=G.usedOwners.card := by
    rw [←Finset.card_union_of_disjoint hTJ,hparts]
  have hcR : (T.card : ℝ)+(J.card : ℝ)=(G.usedOwners.card : ℝ) := by exact_mod_cast hc
  have hn : 1-2*(1/8 : ℝ)≤∑ o∈G.usedOwners,G.ownerNet (1/8 : ℝ) o := by
    rw [G.owner_net_sum]
    exact G.net_lower (by norm_num)
  rw [hsum] at hn
  have hp:=Finset.sum_le_sum (s:=T)
    (fun o ho=>G.seven_mixed_owner_price o (Finset.mem_sdiff.mp ho).1)
  rw [Finset.sum_add_distrib] at hp
  have ha:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D T K hdis
  dsimp only [sevenMixedBudget,sevenMixedCredit]
  change 1≤G.sevenMixedBaseCost-1+
    ((D.B : ℝ)-(G.usedOwners.card : ℝ))*(gapCap : ℝ)+1/4-
      ((∑ o∈J,G.sevenMixedCost o)-(∑ o∈J,G.ownerNet (1/8 : ℝ) o)+
        ((K.card : ℝ)-(J.card : ℝ))*(gapCap : ℝ)-(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o))
  have hcard : (T.card : ℝ)=(G.usedOwners.card : ℝ)-(J.card : ℝ) := by linarith only [hcR]
  rw [hcard] at ha
  linarith only [hn,hp,ha,hcost]

theorem seven_mixed_small_inter_credit (K : Finset (Fin D.B)) (hk : K.card=3)
    (hj : (G.exceptionalOwners K).card≤1)
    (ha : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤1/6) : (7/250 : ℝ)≤G.sevenMixedCredit K := by
  have hn : (0 : ℝ)≤((G.exceptionalOwners K).card : ℝ):=Nat.cast_nonneg _
  have hn1 : ((G.exceptionalOwners K).card : ℝ)≤1 := by exact_mod_cast hj
  have hz:=Finset.sum_le_sum (s:=G.exceptionalOwners K)
    (fun o ho=>G.seven_mixed_zero_margin o (Finset.mem_inter.mp ho).1)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hz
  have hl : ((G.exceptionalOwners K).card : ℝ)*(717/20000)+
      (3-((G.exceptionalOwners K).card : ℝ))*(gapCap : ℝ)-1/6≤G.sevenMixedCredit K := by
    dsimp only [sevenMixedCredit]
    rw [hk]
    norm_num only [Nat.cast_ofNat]
    linarith only [hz,ha]
  norm_num [gapCap] at hl
  linarith only [hl,hn,hn1]

/-- No assumption on the number of NN supporters is needed locally.
The actual tip exclusion leaves at most two real base owners, and the
same endpoint margin is valid for N and NN. -/
theorem seven_mixed_short_cap_credit (hB : D.B=15) (hq : D.outsideCentral.card=0)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) : (7/250 : ℝ)≤G.sevenMixedCredit (window a) := by
  have hk : (window a).card=3 := by
    rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  by_cases hj : (G.exceptionalOwners (window a)).card≤1
  · exact G.seven_mixed_small_inter_credit (window a) hk hj
      (D.short_ear_block_short hB ha).le
  have hne : a≠advance a 2:=(DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a).1
  have hjset : G.exceptionalOwners (window a)={a,advance a 2} := by
    apply Finset.eq_of_subset_of_card_le (G.short_cap_exceptional_subset hq ha)
    have hc : ({a,advance a 2} : Finset (Fin D.B)).card=2 := by simp [hne]
    rw [hc]
    omega
  have hu0 : a∈G.usedOwners := by
    have h : a∈G.exceptionalOwners (window a) := by rw [hjset];simp
    exact (Finset.mem_inter.mp h).1
  have hu2 : advance a 2∈G.usedOwners := by
    have h : advance a 2∈G.exceptionalOwners (window a) := by rw [hjset];simp
    exact (Finset.mem_inter.mp h).1
  have hp:=G.seven_mixed_endpoint_margin a hu0
  have hq':=G.seven_mixed_endpoint_margin (advance a 2) hu2
  have hcap : (∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤
      D.ownerEndpointAllowance a+D.ownerEndpointAllowance (advance a 2) := by
    simpa only [DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq] using
      D.b15_owner_block_endpoint_allowance hB a 3 (Or.inl rfl)
        (D.short_ear_base_adjacent hB ha)
  have hnet : G.ownerNet (1/8 : ℝ) a+G.ownerNet (1/8 : ℝ) (advance a 2)+
      (∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤
        G.sevenMixedCost a+G.sevenMixedCost (advance a 2)+2*(2619/100000) := by
    linarith only [hp,hq',hcap]
  have hcredit : G.sevenMixedCredit (window a)=
      G.sevenMixedCost a+G.sevenMixedCost (advance a 2)-
      G.ownerNet (1/8 : ℝ) a-G.ownerNet (1/8 : ℝ) (advance a 2)+
        (gapCap : ℝ)-(∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    simp [sevenMixedCredit,hjset,hk,hne]
    ring
  rw [hcredit]
  norm_num [gapCap]
  linarith only [hnet]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
