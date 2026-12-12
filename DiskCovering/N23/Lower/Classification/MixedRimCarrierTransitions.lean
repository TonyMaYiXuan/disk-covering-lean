module

public import DiskCovering.N23.Lower.Classification.MixedRimCarrier

@[expose] public section

/-! Exact transition counts on the unchanged original rim. With two
genuine zero fans in an eight-rim, the four marked carrier positions
need not form two separate blocks: two zero fans at distance two give
one additional, nonzero H-H transition. The count below retains that
possibility. Only the two original same-owner transitions are erased.
No contracted polygon or enumeration of cyclic words is used.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def mixedCarrierZeroTransitions (Z : Finset (Fin D.centralBoundary.size)) :
    Finset (Fin D.centralBoundary.size) := Z.image (previous D.centralBoundary)

def mixedCarrierActiveTransitions (Z : Finset (Fin D.centralBoundary.size)) :
    Finset (Fin D.centralBoundary.size) := Finset.univ\D.mixedCarrierZeroTransitions Z

def mixedCarrierHH (Z : Finset (Fin D.centralBoundary.size)) :
    Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i=>i∈D.mixedCarrierMarked Z ∧
    finRotate D.centralBoundary.size i∈D.mixedCarrierMarked Z)

def mixedCarrierCross (Z : Finset (Fin D.centralBoundary.size)) :
    Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i=>
    (i∈D.mixedCarrierMarked Z ∧ finRotate D.centralBoundary.size i∉D.mixedCarrierMarked Z) ∨
    (i∉D.mixedCarrierMarked Z ∧ finRotate D.centralBoundary.size i∈D.mixedCarrierMarked Z))

def mixedCarrierEE (Z : Finset (Fin D.centralBoundary.size)) :
    Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i=>i∉D.mixedCarrierMarked Z ∧
    finRotate D.centralBoundary.size i∉D.mixedCarrierMarked Z)

def mixedCarrierActiveHH (Z : Finset (Fin D.centralBoundary.size)) :
    Finset (Fin D.centralBoundary.size) :=
  D.mixedCarrierHH Z\D.mixedCarrierZeroTransitions Z

theorem mixedCarrierZeroTransitions_card (Z : Finset (Fin D.centralBoundary.size)) :
    (D.mixedCarrierZeroTransitions Z).card=Z.card := by
  unfold mixedCarrierZeroTransitions
  apply Finset.card_image_of_injective
  intro i j hij
  simpa only [next_previous] using congrArg (finRotate D.centralBoundary.size) hij

theorem mixedCarrier_zero_on_set (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) :
    ∀ e∈D.mixedCarrierZeroTransitions Z,D.mixedCarrierTurn Z e=0 := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  exact D.mixedCarrier_zero_transition hq Z i hi (hZ i hi)

/-- The true zero terms are removed from the original sum. The
remaining terms keep their original predecessor/successor endpoints.
-/
theorem mixedCarrier_active_winding (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) :
    (∑ e∈D.mixedCarrierActiveTransitions Z,D.mixedCarrierTurn Z e)=1 := by
  have hz : (∑ e∈D.mixedCarrierZeroTransitions Z,D.mixedCarrierTurn Z e)=0 :=
    Finset.sum_eq_zero (D.mixedCarrier_zero_on_set hq Z hZ)
  rw [mixedCarrierActiveTransitions,
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _),D.mixedCarrier_winding Z,hz,sub_zero]

theorem mixedCarrier_zero_subset_HH (Z : Finset (Fin D.centralBoundary.size)) :
    D.mixedCarrierZeroTransitions Z⊆D.mixedCarrierHH Z := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,?_⟩
  · apply (D.mem_mixedCarrierMarked Z _).mpr
    exact Or.inr (by simpa only [next_previous] using hi)
  · rw [next_previous]
    exact (D.mem_mixedCarrierMarked Z i).mpr (Or.inl hi)

theorem mixedCarrier_active_partition (Z : Finset (Fin D.centralBoundary.size)) :
    D.mixedCarrierActiveTransitions Z=
      D.mixedCarrierActiveHH Z∪D.mixedCarrierCross Z∪D.mixedCarrierEE Z := by
  ext e
  have himp : e∈D.mixedCarrierZeroTransitions Z→
      e∈D.mixedCarrierMarked Z ∧
        finRotate D.centralBoundary.size e∈D.mixedCarrierMarked Z := by
    intro he
    exact (Finset.mem_filter.mp (D.mixedCarrier_zero_subset_HH Z he)).2
  simp only [mixedCarrierActiveTransitions,mixedCarrierActiveHH,mixedCarrierHH,
    mixedCarrierCross,mixedCarrierEE,Finset.mem_sdiff,Finset.mem_union,
    Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem mixedCarrier_active_disjoint (Z : Finset (Fin D.centralBoundary.size)) :
    Disjoint (D.mixedCarrierActiveHH Z) (D.mixedCarrierCross Z) ∧
      Disjoint (D.mixedCarrierActiveHH Z) (D.mixedCarrierEE Z) ∧
      Disjoint (D.mixedCarrierCross Z) (D.mixedCarrierEE Z) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply Finset.disjoint_left.mpr
    intro e he hf
    simp only [mixedCarrierActiveHH,mixedCarrierHH,mixedCarrierCross,mixedCarrierEE,
      Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
    tauto

private theorem indicator_sum {n : ℕ} (T : Finset (Fin n)) :
    (∑ i : Fin n,if i∈T then (1 : ℕ) else 0)=T.card := by
  have hfilter : (Finset.univ.filter (fun i : Fin n=>i∈T))=T := by
    ext i
    simp
  rw [←Finset.sum_filter,hfilter]
  simp

/-- Balance of the two ends of the original cyclic edges gives
2 HH + Cross = 2 H without imposing an order on the H positions.
-/
theorem mixedCarrier_transition_balance (Z : Finset (Fin D.centralBoundary.size)) :
    2*(D.mixedCarrierHH Z).card+(D.mixedCarrierCross Z).card=
      2*(D.mixedCarrierMarked Z).card := by
  let H := D.mixedCarrierMarked Z
  have hpoint (i : Fin D.centralBoundary.size) :
      (if i∈H then (1 : ℕ) else 0)+
        (if finRotate D.centralBoundary.size i∈H then 1 else 0)=
      2*(if i∈D.mixedCarrierHH Z then 1 else 0)+
        (if i∈D.mixedCarrierCross Z then 1 else 0) := by
    by_cases hi : i∈H <;> by_cases hn : finRotate D.centralBoundary.size i∈H
    all_goals
      simp [H] at hi hn
      simp [mixedCarrierHH,mixedCarrierCross,H,hi,hn]
  have hsum :
      (∑ i : Fin D.centralBoundary.size,
        ((if i∈H then (1 : ℕ) else 0)+
          (if finRotate D.centralBoundary.size i∈H then 1 else 0))) =
      ∑ i : Fin D.centralBoundary.size,
        (2*(if i∈D.mixedCarrierHH Z then 1 else 0)+
          (if i∈D.mixedCarrierCross Z then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hpoint i
  have hperm := Equiv.sum_comp (finRotate D.centralBoundary.size)
    (fun i=>if i∈H then (1 : ℕ) else 0)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  simp only [hperm,indicator_sum] at hsum
  change 2*(D.mixedCarrierHH Z).card+(D.mixedCarrierCross Z).card=2*H.card
  omega

theorem mixedCarrier_transition_total (Z : Finset (Fin D.centralBoundary.size)) :
    (D.mixedCarrierHH Z).card+(D.mixedCarrierCross Z).card+
      (D.mixedCarrierEE Z).card=D.centralBoundary.size := by
  have hpoint (i : Fin D.centralBoundary.size) :
      (if i∈D.mixedCarrierHH Z then (1 : ℕ) else 0)+
        (if i∈D.mixedCarrierCross Z then 1 else 0)+
          (if i∈D.mixedCarrierEE Z then 1 else 0)=1 := by
    by_cases hi : i∈D.mixedCarrierMarked Z
    all_goals by_cases hn : finRotate D.centralBoundary.size i∈D.mixedCarrierMarked Z
    all_goals
      simp at hn
      simp [mixedCarrierHH,mixedCarrierCross,mixedCarrierEE,hi,hn]
  have hsum :
      (∑ i : Fin D.centralBoundary.size,
        ((if i∈D.mixedCarrierHH Z then (1 : ℕ) else 0)+
          (if i∈D.mixedCarrierCross Z then 1 else 0)+
            (if i∈D.mixedCarrierEE Z then 1 else 0))) =
      ∑ _i : Fin D.centralBoundary.size,(1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hpoint i
  simpa only [Finset.sum_add_distrib,indicator_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id] using hsum

private theorem rotate_closed_eq_univ {n : ℕ} (T : Finset (Fin n))
    (hne : T.Nonempty) (hnext : ∀ i∈T,finRotate n i∈T) : T=Finset.univ := by
  obtain ⟨i,hi⟩ := hne
  have hit (k : ℕ) : (finRotate n)^[k] i∈T := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hnext _ ih
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  have he : (finRotate n)^[n-i.val+j.val] i=j := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hsum : i.val+(n-i.val+j.val)=n+j.val := by have h:=i.isLt;omega
    rw [hsum,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_eq_of_lt j.isLt]
    exact Nat.mod_eq_of_lt j.isLt
  exact he ▸ hit (n-i.val+j.val)

private theorem mixedCarrier_HH_lt_marked
    (hs : D.centralShell.card=8) (Z : Finset (Fin D.centralBoundary.size))
    (hcard : (D.mixedCarrierMarked Z).card=4) :
    (D.mixedCarrierHH Z).card<4 := by
  have hsub : D.mixedCarrierHH Z⊆D.mixedCarrierMarked Z := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.1
  have hle := Finset.card_le_card hsub
  by_contra hnot
  have heq : D.mixedCarrierHH Z=D.mixedCarrierMarked Z :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnext (i : Fin D.centralBoundary.size) (hi : i∈D.mixedCarrierMarked Z) :
      finRotate D.centralBoundary.size i∈D.mixedCarrierMarked Z := by
    rw [←heq] at hi
    exact (Finset.mem_filter.mp hi).2.2
  have hfull := rotate_closed_eq_univ (D.mixedCarrierMarked Z)
    (Finset.card_pos.mp (by omega)) hnext
  rw [hfull,Finset.card_univ,Fintype.card_fin,D.centralBoundary_size,hs] at hcard
  omega

/-- With two marked genuine zeros there are no further zero fans,
by the existing global at-most-two theorem. A remaining H-H transition
therefore has two different original support owners.
-/
theorem mixedCarrier_activeHH_support_ne (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) (hcard : Z.card=2)
    {e : Fin D.centralBoundary.size} (he : e∈D.mixedCarrierActiveHH Z) :
    D.supportOwner e≠D.supportOwner (finRotate D.centralBoundary.size e) := by
  have hsub : Z⊆D.zeroFans := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hZ i hi⟩
  have hfull : Z=D.zeroFans := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard]
    exact D.zero_fan_count_le_two hq)
  intro hsame
  have hz : D.fanLength (finRotate D.centralBoundary.size e)=0 := by
    apply (D.fan_zero_iff_support_repeat hq _).mpr
    simpa only [previous,Equiv.symm_apply_apply] using hsame
  have hn : finRotate D.centralBoundary.size e∈Z := by
    rw [hfull]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  have hzero : e∈D.mixedCarrierZeroTransitions Z :=
    Finset.mem_image.mpr ⟨finRotate D.centralBoundary.size e,hn,
      (finRotate D.centralBoundary.size).symm_apply_apply e⟩
  exact (Finset.mem_sdiff.mp he).2 hzero

/-- The value h counts only genuine H-H transitions between two
different original owner carriers; the two zero transitions have
already been removed. Cross includes both H-E orientations.
-/
theorem mixedCarrier_two_zero_census (hq : D.outsideCentral.card=0)
    (hs : D.centralShell.card=8) (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) (hcard : Z.card=2) :
    let h := (D.mixedCarrierActiveHH Z).card
    (h=0 ∨ h=1) ∧
      (D.mixedCarrierZeroTransitions Z).card=2 ∧
      (D.mixedCarrierCross Z).card=4-2*h ∧
      (D.mixedCarrierEE Z).card=2+h := by
  dsimp only
  have hH : (D.mixedCarrierMarked Z).card=4 := by
    rw [D.mixedCarrierMarked_card hq Z hZ,hcard]
  have hzero : (D.mixedCarrierZeroTransitions Z).card=2 := by
    rw [D.mixedCarrierZeroTransitions_card Z,hcard]
  have hhpos := Finset.card_le_card (D.mixedCarrier_zero_subset_HH Z)
  have hactive : (D.mixedCarrierActiveHH Z).card=(D.mixedCarrierHH Z).card-2 := by
    rw [mixedCarrierActiveHH,
      Finset.card_sdiff_of_subset (D.mixedCarrier_zero_subset_HH Z),hzero]
  have hh := D.mixedCarrier_HH_lt_marked hs Z hH
  have hbalance := D.mixedCarrier_transition_balance Z
  have htotal := D.mixedCarrier_transition_total Z
  have hsize : D.centralBoundary.size=8 := D.centralBoundary_size.trans hs
  rw [hzero] at hhpos
  rw [hH] at hbalance
  constructor
  · omega
  · exact ⟨hzero,by omega,by omega⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
