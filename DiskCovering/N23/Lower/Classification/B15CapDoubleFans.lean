module

public import DiskCovering.N23.Lower.Classification.B15CapNN
public import DiskCovering.N23.Lower.Classification.B15FourFansCaps
public import DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation
public import DiskCovering.N23.Lower.Geometry.MixedClusterBudget
meta import DiskCovering.N23.Lower.Classification.B15CapNN
meta import DiskCovering.N23.Lower.Classification.B15FourFansCaps
meta import DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation
meta import DiskCovering.N23.Lower.Geometry.MixedClusterBudget

@[expose] public section

/-! The last base-fan value in the single-cap, seven-wheel, two-repeat
branch. The fourteen-position collar is used only to index its real
noncap fan edges. Every cluster below is mapped back to the original
fifteen owner labels, including the original cap tip.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (b15_no_radial_cap_cluster b15_no_radial_five_cluster)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar OriginEarStar.NormalOwnerGrouping
open scoped BigOperators Classical
noncomputable section

namespace B15Ear
variable {D : StrictVoronoiCover} (P : D.B15Ear)

include P in
/-- The actual two repeated normal fibers give two distinct zero fans.
This supplies the reverse of the earlier zero-to-repeated injection. -/
theorem two_repeated_zero_count (S : OriginStar D) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) : D.zeroFans.card=2 := by
  let G:=P.normalGrouping S hd
  let hq:=(D.fifteen_owner_central_counts P.boundary).2.2
  let f : G.PairOwner → {i // i∈D.zeroFans}:=
    fun o=>⟨(G.pair o).nextIndex,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(G.pair o).zero_middle hq⟩⟩
  have hinj : Function.Injective f := by
    intro o p he
    apply Subtype.ext
    have hi : (G.pair o).nextIndex=(G.pair p).nextIndex:=congrArg Subtype.val he
    have hs:=congrArg D.supportOwner hi
    rw [(G.pair o).support_next,(G.pair p).support_next,G.pair_owner,G.pair_owner] at hs
    exact hs
  have hlo:=Fintype.card_le_of_injective f hinj
  have hp : Fintype.card G.PairOwner=2:=(P.normalGrouping_two_counts S hd hr).2.1
  simp only [Fintype.card_coe,hp] at hlo
  exact le_antisymm (D.zero_fan_count_le_two hq) hlo

structure CapFrame where
  base : Fin D.centralBoundary.size
  first : P.fanOwner (D.fifteen_owner_central_counts P.boundary).2.2 base 0=0
  base_length : D.fanLength base=1

namespace CapFrame
variable {P} (F : P.CapFrame)

abbrev outside (_F : P.CapFrame) : D.outsideCentral.card=0 :=
  (D.fifteen_owner_central_counts P.boundary).2.2

theorem rim_size (_F : P.CapFrame) : D.centralBoundary.size=7 :=
  D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1

def shift (b i : Fin 7) : Fin 7:=⟨(b.val+i.val)%7,Nat.mod_lt _ (by decide)⟩

theorem shift_bijective (b : Fin 7) : Function.Bijective (shift b) := by
  have h : ∀ b : Fin 7,Function.Bijective (shift b) := by native_decide
  exact h b

private theorem shift_zero (b : Fin 7) : shift b 0=b := by
  apply Fin.ext
  simp only [shift,Fin.val_zero,Nat.add_zero,Nat.mod_eq_of_lt b.isLt]

private theorem shift_next (b i : Fin 7) :
    shift b (finRotate 7 i)=finRotate 7 (shift b i) := by
  have h : ∀ b i : Fin 7,shift b (finRotate 7 i)=finRotate 7 (shift b i) := by native_decide
  exact h b i

def rimEquiv : Fin 7 ≃ Fin D.centralBoundary.size :=
  (Equiv.ofBijective (shift (Fin.cast F.rim_size F.base))
    (shift_bijective (Fin.cast F.rim_size F.base))).trans (finCongr F.rim_size.symm)

abbrev rimIndex (i : Fin 7) : Fin D.centralBoundary.size:=F.rimEquiv i
def fan : DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.Fan:=fun i=>D.fanLength (F.rimIndex i)

theorem rimIndex_zero : F.rimIndex 0=F.base := by
  change Fin.cast F.rim_size.symm (shift (Fin.cast F.rim_size F.base) 0)=F.base
  rw [shift_zero]
  rfl

theorem rimIndex_next (i : Fin 7) :
    finRotate D.centralBoundary.size (F.rimIndex i)=F.rimIndex (finRotate 7 i) := by
  apply Fin.ext
  have h:=congrArg Fin.val (shift_next (Fin.cast F.rim_size F.base) i)
  change (finRotate D.centralBoundary.size
      (Fin.cast F.rim_size.symm (shift (Fin.cast F.rim_size F.base) i))).val=
    (Fin.cast F.rim_size.symm (shift (Fin.cast F.rim_size F.base) (finRotate 7 i))).val
  simpa only [Fin.val_cast,finRotate_val,F.rim_size] using h.symm

theorem rimIndex_succ (i : Fin 6) :
    F.rimIndex i.succ=finRotate D.centralBoundary.size (F.rimIndex i.castSucc) := by
  rw [F.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val+1<7 by omega)).symm

theorem fan_zero : F.fan 0=1 := by
  change D.fanLength (F.rimIndex 0)=1
  rw [F.rimIndex_zero]
  exact F.base_length

theorem fan_sum : (∑ i,F.fan i)=14 := by
  exact (Equiv.sum_comp F.rimEquiv D.fanLength).trans (P.fanLength_sum F.outside)

theorem fan_filter_card (v : ℕ) :
    ((Finset.univ : Finset (Fin 7)).filter (fun i=>F.fan i=v)).card=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
        (fun i=>D.fanLength i=v)).card := by
  have he : (((Finset.univ : Finset (Fin 7)).filter (fun i=>F.fan i=v)).image F.rimIndex)=
      ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter (fun i=>D.fanLength i=v)) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro hj
      obtain ⟨i,rfl⟩:=F.rimEquiv.surjective j
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩,rfl⟩
  rw [←he,Finset.card_image_of_injective _ F.rimEquiv.injective]

theorem fan_bound (i : Fin 7) : F.fan i≤4 := by
  have h:=D.fanLength_bound F.outside (F.rimIndex i)
  change D.fanLength (F.rimIndex i)≤4
  exact (show D.fanLength (F.rimIndex i)≤_ from h).trans (by simp [P.boundary])

theorem fan_four_count :
    ((Finset.univ : Finset (Fin 7)).filter (fun i=>F.fan i=4)).card≤1 := by
  rw [F.fan_filter_card]
  exact D.b15_at_most_one_four_fan_any_cap P.boundary F.outside

theorem fan_no_adjacent_zero (i : Fin 7) (hi : F.fan i=0) :
    F.fan (finRotate 7 i)≠0 := by
  have h:=D.no_adjacent_zero_fans F.outside (F.rimIndex i) hi
  rw [F.rimIndex_next] at h
  exact h

theorem fan_adjacent_le_six (i : Fin 7) : F.fan i+F.fan (finRotate 7 i)≤6 := by
  have h:=D.b15_adjacent_fan_sum_le_six P.boundary F.outside (F.rimIndex i)
  rw [F.rimIndex_next] at h
  exact h

theorem fan_start_next (i : Fin 6) :
    P.fanOwner F.outside (F.rimIndex i.succ) 0=
      (finRotate 14)^[F.fan i.castSucc] (P.fanOwner F.outside (F.rimIndex i.castSucc) 0) := by
  rw [P.fanOwner_first_previous_last,F.rimIndex_succ,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
    Equiv.symm_apply_apply,P.fanOwner_iterate]
  rfl

theorem fan_start_prefix (i : Fin 7) :
    P.fanOwner F.outside (F.rimIndex i) 0=
      (finRotate 14)^[DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.prefix F.fan i] 0 := by
  refine Fin.induction ?_ ?_ i
  · rw [DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.prefix_zero,F.rimIndex_zero]
    exact F.first
  · intro j ih
    rw [F.fan_start_next,ih,←Function.iterate_add_apply,
      DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.prefix_step]
    rw [Nat.add_comm (F.fan j.castSucc) (DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.prefix F.fan j.castSucc)]

theorem fan_owner_prefix (i : Fin 7) (k : Fin (D.fanLength (F.rimIndex i)+1)) :
    P.fanOwner F.outside (F.rimIndex i) k=
      ⟨(DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.prefix F.fan i+k.val)%14,Nat.mod_lt _ (by decide)⟩ := by
  rw [P.fanOwner_iterate,F.fan_start_prefix,←Function.iterate_add_apply]
  apply Fin.ext
  rw [finRotate_iterate_val]
  simp only [Fin.val_zero,Nat.zero_add]
  congr 1
  exact Nat.add_comm _ _

def liftOwner (_F : P.CapFrame) (j : Fin 14) : Fin D.B:=P.index (DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma j)

theorem liftOwner_injective : Function.Injective F.liftOwner :=
  P.index_injective.comp DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma_injective

theorem fanOwners_image (i : Fin 7) :
    D.fanOwners F.outside (F.rimIndex i)=
      (DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.owners F.fan i).image F.liftOwner := by
  ext o
  constructor
  · intro ho
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
    rw [P.original_fanOwner,F.fan_owner_prefix]
    apply Finset.mem_image.mpr
    refine ⟨_,?_,rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨k.val,Finset.mem_range.mpr k.isLt,rfl⟩
  · intro ho
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ho
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
    let l : Fin (D.fanLength (F.rimIndex i)+1):=⟨k,Finset.mem_range.mp hk⟩
    apply Finset.mem_image.mpr
    refine ⟨l,Finset.mem_univ _,?_⟩
    rw [P.original_fanOwner,F.fan_owner_prefix]
    rfl

theorem adjacentFanOwners_image (i : Fin 7) :
    D.adjacentFanOwners F.outside (F.rimIndex i)=
      (DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.adjacentOwners F.fan i).image F.liftOwner := by
  rw [DiskCovering.N23.Lower.Classification.StrictVoronoiCover.adjacentFanOwners,F.rimIndex_next,F.fanOwners_image,F.fanOwners_image]
  simp only [DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.adjacentOwners,Finset.image_union]

theorem liftOwner_cap (j : Fin 14) :
    F.liftOwner j∈P.capOwners ↔ j∈DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.capEndpoints := by
  simp only [liftOwner,capOwners,DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.capEndpoints,
    Finset.mem_insert,Finset.mem_singleton,P.index_injective.eq_iff]
  fin_cases j <;> norm_num [DiskCovering.N23.Lower.Classification.PeeledFifteen.gamma]

theorem image_disjoint_cap {T : Finset (Fin 14)}
    (hT : Disjoint T DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.capEndpoints) :
    Disjoint (T.image F.liftOwner) P.capOwners := by
  apply Finset.disjoint_left.mpr
  intro o ho hc
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ho
  exact Finset.disjoint_left.mp hT hj ((F.liftOwner_cap j).mp hc)

theorem images_disjoint {T V : Finset (Fin 14)} (h : Disjoint T V) :
    Disjoint (T.image F.liftOwner) (V.image F.liftOwner) := by
  apply Finset.disjoint_left.mpr
  intro o ho hv
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ho
  obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hv
  have hkj:=F.liftOwner_injective he
  subst k
  exact Finset.disjoint_left.mp h hj hk

theorem cap_close (_F : P.CapFrame) (o : Fin D.B) (ho : o∈P.capOwners) :
    length (vsub (D.center (D.boundary.owner o)) (D.witness P.cap))≤D.rho := by
  rw [P.capOwners_indices] at ho
  exact D.outerIndices_witness P.cap ho

/-- Each alternative supplied by the small index checker maps to two
actual disjoint groups of original owners and therefore a strict circle
budget. Neither of the three endpoints of the cap is discarded. -/
theorem separated_false (q : Fin 7) (hq : F.fan q=4)
    (hsep : DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.Separated F.fan q) : False := by
  have hfour : (D.fanOwners F.outside (F.rimIndex q)).card=5 := by
    rw [D.fanOwners_card]
    change F.fan q+1=5
    omega
  rcases hsep with hdis | ⟨i,hi,hni,hdis | hdis⟩
  · have hdis' : Disjoint (D.fanOwners F.outside (F.rimIndex q)) P.capOwners := by
      rw [F.fanOwners_image]
      exact F.image_disjoint_cap hdis
    exact D.b15_no_five_triple_clusters P.boundary _ _ hfour P.capOwners_card hdis'
      (D.center (D.centralBoundary.vertex (F.rimIndex q))) (D.witness P.cap)
      (D.fanOwners_close F.outside (F.rimIndex q)) F.cap_close
  · have hseven : (D.adjacentFanOwners F.outside (F.rimIndex i)).card=7 := by
      rw [D.adjacentFanOwners_card,F.rimIndex_next]
      change F.fan i+F.fan (finRotate 7 i)+1=7
      omega
    have hdis' : Disjoint (D.adjacentFanOwners F.outside (F.rimIndex i)) P.capOwners := by
      rw [F.adjacentFanOwners_image]
      exact F.image_disjoint_cap hdis
    apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b15_no_radial_cap_cluster D) P.boundary _ _ ?_
      (D.adjacentFanWitness (F.rimIndex i)) (D.witness P.cap)
      (D.adjacentFanWitness_radial (F.rimIndex i))
      (D.adjacentFanOwners_close F.outside (F.rimIndex i)) F.cap_close
    rw [Finset.card_union_of_disjoint hdis',hseven,P.capOwners_card]
  · have hseven : (D.adjacentFanOwners F.outside (F.rimIndex i)).card=7 := by
      rw [D.adjacentFanOwners_card,F.rimIndex_next]
      change F.fan i+F.fan (finRotate 7 i)+1=7
      omega
    have hdis' : Disjoint (D.adjacentFanOwners F.outside (F.rimIndex i))
        (D.fanOwners F.outside (F.rimIndex q)) := by
      rw [F.adjacentFanOwners_image,F.fanOwners_image]
      exact F.images_disjoint hdis
    apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b15_no_radial_five_cluster D) P.boundary _ _ ?_
      (D.adjacentFanWitness (F.rimIndex i)) (D.center (D.centralBoundary.vertex (F.rimIndex q)))
      (D.adjacentFanWitness_radial (F.rimIndex i))
      (D.adjacentFanOwners_close F.outside (F.rimIndex i))
      (D.fanOwners_close F.outside (F.rimIndex q))
    rw [Finset.card_union_of_disjoint hdis',hseven,hfour]

include F in
theorem two_zero_false (hz : D.zeroFans.card=2) : False := by
  have hz' : ((Finset.univ : Finset (Fin 7)).filter (fun i=>F.fan i=0)).card=2 := by
    rw [F.fan_filter_card]
    exact hz
  obtain ⟨q,hq,hsep⟩:=DiskCovering.N23.Lower.Geometry.SevenFanCapSeparation.separated F.fan F.fan_zero F.fan_sum
    F.fan_bound hz' F.fan_four_count F.fan_no_adjacent_zero F.fan_adjacent_le_six
  exact F.separated_false q hq hsep

end CapFrame

/-- A base-one collar with two actual zero fans is impossible regardless
of the degree or shape of the central root star. -/
theorem base_one_two_zero_false (i : Fin D.centralBoundary.size)
    (k : Fin (D.fanLength i))
    (hbase : P.fanOwner (D.fifteen_owner_central_counts P.boundary).2.2 i k.castSucc=0)
    (hi : D.fanLength i=1) (hz : D.zeroFans.card=2) : False := by
  have hk0 : k.castSucc=0 := by
    apply Fin.ext
    have hk:=k.isLt
    simp only [Fin.val_castSucc,Fin.val_zero]
    omega
  let F : P.CapFrame:=⟨i,by simpa only [hk0] using hbase,hi⟩
  exact F.two_zero_false hz

include P in
/-- Complete actual single-cap, seven-wheel, two-repeat exclusion.
The base length is first forced to one by the NN arc price; its remaining
physical fan arrangement is then excluded by the mixed cluster budgets.
-/
theorem two_repeated_impossible (S : OriginStar D) (hd : D.rootDegree=7)
    (hr : D.centralAngularCycle.repeatedOwners.card=2) : False := by
  let hq:=(D.fifteen_owner_central_counts P.boundary).2.2
  obtain ⟨i,k,hbase,_,_⟩:=P.distinguished_fan_exists hq
  have hi:=P.two_repeated_base_fan_eq_one S hd hr i k hbase
  exact P.base_one_two_zero_false i k hbase hi (P.two_repeated_zero_count S hd hr)

end B15Ear

variable (D : StrictVoronoiCover)

theorem b15_single_cap_seven_wheel_repeated_le_one (hB : D.B=15)
    (hc : D.capCount=1) (hd : D.rootDegree=7) : D.centralAngularCycle.repeatedOwners.card≤1 := by
  have hu:=D.centralAngularCycle.actual_repeated_count_le_two
  by_contra hn
  have hr : D.centralAngularCycle.repeatedOwners.card=2 := by omega
  obtain ⟨P⟩:=D.b15_ear_exists hB hc
  exact P.two_repeated_impossible D.chosenOriginStar hd hr

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
