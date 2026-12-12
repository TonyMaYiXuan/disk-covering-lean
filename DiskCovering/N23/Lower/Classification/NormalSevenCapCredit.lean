module

public import DiskCovering.N23.Lower.Classification.B15ShortCapCredit
public import DiskCovering.N23.Lower.Geometry.SevenWheelPriceInput

@[expose] public section

/-! Reprice actual ordinary root faces at eta = 1/8.  The owner grouping,
turns, phases and original arcs are unchanged.  With no repeated owner,
every selected packet is an ordinary face.  Each genuine short cap then
saves 57/2000; only disjoint original owner windows may add their savings.
The numerical gates live in SevenWheelPriceInput, independently of the
physical owner bookkeeping in this module. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

theorem seven_no_repeated_owner (hr : G.repeatCount=0) (o : Fin D.B) :
    o∉G.repeatedOwners := by
  have he : G.repeatedOwners=∅:=Finset.card_eq_zero.mp hr
  rw [he]
  exact Finset.notMem_empty o

theorem seven_owner_price (hr : G.repeatCount=0) (o : Fin D.B)
    (ho : o∈G.usedOwners) : G.ownerNet (1/8 : ℝ) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o≤831/5000 := by
  let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,G.seven_no_repeated_owner hr o⟩⟩
  rw [show G.ownerNet (1/8 : ℝ) o=G.singleNet (1/8 : ℝ) p from G.ownerNet_single _ p]
  have ht:=edgeTurn_le_edgeView D S (G.single p).val
  have hc:=normal_capacity D S (G.single p)
  have ho' : D.supportOwner (normalIndex D S (G.single p).val (G.single p).property)=o :=
    G.single_owner p
  rw [ho'] at hc
  have hp:=DiskCovering.N23.Lower.Geometry.SevenWheelPriceInput.ordinary_bound
    (D.physical_arc o) (edgePhase_mem D S (G.single p).val)
  change edgeView D S (G.single p).val≤E U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o)
    (edgePhase D S (G.single p).val) at hc
  unfold singleNet
  linarith only [ht,hc,hp]

theorem seven_owner_zero_price (hr : G.repeatCount=0) (o : Fin D.B)
    (ho : o∈G.usedOwners) : G.ownerNet (1/8 : ℝ) o≤13/100 := by
  let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,G.seven_no_repeated_owner hr o⟩⟩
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
  linarith only [ht,hc,hp]

theorem seven_owner_endpoint_price (hr : G.repeatCount=0) (o : Fin D.B)
    (ho : o∈G.usedOwners) :
    G.ownerNet (1/8 : ℝ) o+D.ownerEndpointAllowance o≤4801/25000 := by
  let p : G.SingleOwner:=⟨o,Finset.mem_sdiff.mpr ⟨ho,G.seven_no_repeated_owner hr o⟩⟩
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
  linarith only [ht,hc,hp]

def sevenCredit (K : Finset (Fin D.B)) : ℝ :=
  ((G.exceptionalOwners K).card : ℝ)*(831/5000)-
    (∑ o∈G.exceptionalOwners K,G.ownerNet (1/8 : ℝ) o)+
    ((K.card : ℝ)-((G.exceptionalOwners K).card : ℝ))*(gapCap : ℝ)-
      (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)

def sevenOrdinaryBudget : ℝ :=
  (G.usedOwners.card : ℝ)*(831/5000)-1+
    ((D.B : ℝ)-(G.usedOwners.card : ℝ))*(gapCap : ℝ)+1/4

theorem seven_credit_budget (hr : G.repeatCount=0) (K : Finset (Fin D.B)) :
    1≤G.sevenOrdinaryBudget-G.sevenCredit K := by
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
      by_cases hk : o∈K
      · exact Or.inr ⟨ho,hk⟩
      · exact Or.inl ⟨ho,hk⟩
  have hsum : (∑ o∈G.usedOwners,G.ownerNet (1/8 : ℝ) o)=
      (∑ o∈T,G.ownerNet (1/8 : ℝ) o)+(∑ o∈J,G.ownerNet (1/8 : ℝ) o) := by
    rw [←hparts,Finset.sum_union hTJ]
  have hc : T.card+J.card=G.usedOwners.card := by
    rw [←Finset.card_union_of_disjoint hTJ,hparts]
  have hcR : (T.card : ℝ)+(J.card : ℝ)=(G.usedOwners.card : ℝ) := by exact_mod_cast hc
  have hn : 1-2*(1/8 : ℝ)≤∑ o∈G.usedOwners,G.ownerNet (1/8 : ℝ) o := by
    rw [G.owner_net_sum]
    exact G.net_lower (by norm_num)
  rw [hsum] at hn
  have hp:=Finset.sum_le_sum (s:=T)
    (fun o ho=>G.seven_owner_price hr o (Finset.mem_sdiff.mp ho).1)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hp
  have ha:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D T K hdis
  dsimp only [sevenOrdinaryBudget,sevenCredit]
  change 1≤(G.usedOwners.card : ℝ)*(831/5000)-1+
    ((D.B : ℝ)-(G.usedOwners.card : ℝ))*(gapCap : ℝ)+1/4-
      ((J.card : ℝ)*(831/5000)-(∑ o∈J,G.ownerNet (1/8 : ℝ) o)+
        ((K.card : ℝ)-(J.card : ℝ))*(gapCap : ℝ)-(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o))
  have hcard : (T.card : ℝ)=(G.usedOwners.card : ℝ)-(J.card : ℝ) := by linarith only [hcR]
  rw [hcard] at hp ha
  linarith only [hn,hp,ha]

theorem seven_credit_disjoint_union (K L : Finset (Fin D.B)) (hdis : Disjoint K L) :
    G.sevenCredit (K∪L)=G.sevenCredit K+G.sevenCredit L := by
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
    exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hl).2
  simp only [sevenCredit,hj,Finset.sum_union hdis,Finset.sum_union hdj,
    Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hdj,Nat.cast_add]
  ring

theorem seven_two_credit_budget (hr : G.repeatCount=0)
    (K L : Finset (Fin D.B)) (hdis : Disjoint K L) :
    1≤G.sevenOrdinaryBudget-G.sevenCredit K-G.sevenCredit L := by
  have h:=G.seven_credit_budget hr (K∪L)
  rw [G.seven_credit_disjoint_union K L hdis] at h
  linarith only [h]

theorem seven_three_owner_small_inter_credit (hr : G.repeatCount=0)
    (K : Finset (Fin D.B)) (hk : K.card=3)
    (hj : (G.exceptionalOwners K).card≤1)
    (ha : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤1/6) : (57/2000 : ℝ)≤G.sevenCredit K := by
  have hn : (0 : ℝ)≤((G.exceptionalOwners K).card : ℝ):=Nat.cast_nonneg _
  have hn1 : ((G.exceptionalOwners K).card : ℝ)≤1 := by exact_mod_cast hj
  have hz : (∑ o∈G.exceptionalOwners K,G.ownerNet (1/8 : ℝ) o)≤
      ((G.exceptionalOwners K).card : ℝ)*(13/100) := by
    calc
      _≤∑ _o∈G.exceptionalOwners K,(13/100 : ℝ) := by
        apply Finset.sum_le_sum
        intro o ho
        exact G.seven_owner_zero_price hr o (Finset.mem_inter.mp ho).1
      _=_ := by simp only [Finset.sum_const,nsmul_eq_mul]
  have hl : ((G.exceptionalOwners K).card : ℝ)*(831/5000)-
      ((G.exceptionalOwners K).card : ℝ)*(13/100)+
      (3-((G.exceptionalOwners K).card : ℝ))*(gapCap : ℝ)-1/6≤G.sevenCredit K := by
    dsimp only [sevenCredit]
    rw [hk]
    norm_num only [Nat.cast_ofNat]
    linarith only [hz,ha]
  norm_num [gapCap] at hl
  linarith only [hl,hn,hn1]

/-- The zero, one and two selected-endpoint cases retain all three
original arcs.  The middle owner is excluded by the true short-ear star,
and two endpoints are paid jointly through their actual OO base edge. -/
theorem seven_short_cap_credit (hB : D.B=15) (hq : D.outsideCentral.card=0)
    (hr : G.repeatCount=0) {a : Fin D.B} (ha : a∈D.shortEarStarts) :
    (57/2000 : ℝ)≤G.sevenCredit (window a) := by
  have hk : (window a).card=3 := by
    rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB a 3 (by omega)]
  by_cases hj : (G.exceptionalOwners (window a)).card≤1
  · exact G.seven_three_owner_small_inter_credit hr (window a) hk hj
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
  have hp:=G.seven_owner_endpoint_price hr a hu0
  have hq':=G.seven_owner_endpoint_price hr (advance a 2) hu2
  have hcap : (∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤
      D.ownerEndpointAllowance a+D.ownerEndpointAllowance (advance a 2) := by
    simpa only [DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq] using
      D.b15_owner_block_endpoint_allowance hB a 3 (Or.inl rfl)
        (D.short_ear_base_adjacent hB ha)
  have hnet : G.ownerNet (1/8 : ℝ) a+G.ownerNet (1/8 : ℝ) (advance a 2)+
      (∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤2*(4801/25000) := by
    linarith only [hp,hq',hcap]
  have hcredit : G.sevenCredit (window a)=2*(831/5000)-
      G.ownerNet (1/8 : ℝ) a-G.ownerNet (1/8 : ℝ) (advance a 2)+
        (gapCap : ℝ)-(∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    simp [sevenCredit,hjset,hk,hne]
    ring
  rw [hcredit]
  norm_num [gapCap]
  linarith only [hnet]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
