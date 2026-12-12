module

public import DiskCovering.N23.Lower.Classification.R1ThreeFanCount
public import DiskCovering.N23.Lower.Classification.R1EarEnergy
public import DiskCovering.N23.Lower.Classification.NormalCapBudget
public import DiskCovering.N23.Lower.Geometry.R1TwoClusterPriceInput

@[expose] public section

/-! Two actual length-three fans in the positive, cap-free B14
eight-wheel split the eight physical support owners into four inside
their union and four outside. All original owner arcs are retained.
The exact two-line E price excludes a total cluster arc at most 13/25.
No fan word, independent shallow realization or new geometric goal is
introduced. The remaining large-cluster condition is a necessary
condition, not an exclusion of the entire R1 parent domain.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def fullSupportOwners : Finset (Fin D.B) := Finset.univ.image D.supportOwner

def threeFanArc (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : ℝ :=
  ∑ o∈D.fanOwners hq i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o

def threeFanPairOwners (hq : D.outsideCentral.card=0)
    (i j : Fin D.centralBoundary.size) : Finset (Fin D.B) :=
  D.fanOwners hq i∪D.fanOwners hq j

private theorem positive_internal_owner_not_support
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1))
    (hk0 : 0<k.val) (hk1 : k.val<D.fanLength i)
    (j : Fin D.centralBoundary.size) : D.fanOwner hq i k≠D.supportOwner j := by
  intro he
  let n := finRotate D.centralBoundary.size j
  let ki : Fin (D.fanLength i) := ⟨k.val,hk1⟩
  let kn : Fin (D.fanLength n) := ⟨0,hpos n⟩
  have hki : ki.castSucc=k := Fin.ext rfl
  have hkn : kn.castSucc=(0 : Fin (D.fanLength n+1)) := Fin.ext rfl
  have hp : D.fanPosition hq ⟨i,ki⟩=D.fanPosition hq ⟨n,kn⟩ := by
    change D.fanOwner hq i ki.castSucc=D.fanOwner hq n kn.castSucc
    rw [hki,hkn,D.fanOwner_first]
    simpa only [n,previous,Equiv.symm_apply_apply] using he
  have hv := congrArg
    (fun p : Σ l : Fin D.centralBoundary.size,Fin (D.fanLength l)=>p.2.val)
    (D.fanPosition_injective hq hc hp)
  change k.val=0 at hv
  omega

/-- Exactly the first and last original owners of a positive fan are
support owners. Its strictly internal original owners cannot be charged
at another rim edge. -/
theorem positive_fan_support_intersection
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i) (i : Fin D.centralBoundary.size) :
    D.fullSupportOwners∩D.fanOwners hq i=
      {D.supportOwner (previous D.centralBoundary i),D.supportOwner i} := by
  ext o
  constructor
  · intro ho
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ho).1
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ho).2
    by_cases hk0 : k.val=0
    · have he : k=0 := Fin.ext hk0
      have ho' : o=D.supportOwner (previous D.centralBoundary i) := by
        rw [←hk,he,D.fanOwner_first]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl ho'
    · by_cases hklast : k.val=D.fanLength i
      · have he : k=Fin.last (D.fanLength i) := Fin.ext hklast
        have ho' : o=D.supportOwner i := by rw [←hk,he,D.fanOwner_last]
        simp only [Finset.mem_insert,Finset.mem_singleton]
        exact Or.inr ho'
      · have hkpos : 0<k.val := Nat.pos_of_ne_zero hk0
        have hkinner : k.val<D.fanLength i := by have hb:=k.isLt;omega
        exact (D.positive_internal_owner_not_support hq hc hpos i k hkpos hkinner j
          (hk.trans hj.symm)).elim
  · intro ho
    rcases (show o=D.supportOwner (previous D.centralBoundary i) ∨
        o=D.supportOwner i by simpa only [Finset.mem_insert,Finset.mem_singleton] using ho)
      with rfl | rfl
    · apply Finset.mem_inter.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨previous D.centralBoundary i,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,D.fanOwner_first hq i⟩
    · apply Finset.mem_inter.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr
          ⟨Fin.last (D.fanLength i),Finset.mem_univ _,D.fanOwner_last hq i⟩

theorem positive_fan_support_card
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i) (i : Fin D.centralBoundary.size) :
    (D.fullSupportOwners∩D.fanOwners hq i).card=2 := by
  have hne : D.supportOwner (previous D.centralBoundary i)≠D.supportOwner i :=
    (D.support_injective_of_positive_fans hq hc hpos).ne (D.previous_ne_self i)
  rw [D.positive_fan_support_intersection hq hc hpos i]
  simp only [Finset.card_pair hne]

theorem eight_fullSupportOwners_card (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i) : D.fullSupportOwners.card=8 := by
  rw [fullSupportOwners,Finset.card_image_of_injective _
    (D.support_injective_of_positive_fans hq hc hpos),Finset.card_univ,
    Fintype.card_fin,D.centralBoundary_size,hs]

theorem threeFanPairOwners_card (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    (D.threeFanPairOwners hq i j).card=8 := by
  rw [threeFanPairOwners,Finset.card_union_of_disjoint
    (D.b14_positive_three_fans_disjoint hB hq hc hpos i j hne hi hj),
    D.fanOwners_card,D.fanOwners_card,hi,hj]

theorem threeFanPairOwners_arc (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    (∑ o∈D.threeFanPairOwners hq i j,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=D.threeFanArc hq i+D.threeFanArc hq j := by
  rw [threeFanPairOwners,Finset.sum_union
    (D.b14_positive_three_fans_disjoint hB hq hc hpos i j hne hi hj)]
  rfl

theorem threeFanPair_support_card (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    (D.fullSupportOwners∩D.threeFanPairOwners hq i j).card=4 := by
  have hdis := D.b14_positive_three_fans_disjoint hB hq hc hpos i j hne hi hj
  have hd : Disjoint (D.fullSupportOwners∩D.fanOwners hq i)
      (D.fullSupportOwners∩D.fanOwners hq j) := by
    apply Finset.disjoint_left.mpr
    intro o hoi hoj
    exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp hoi).2
      (Finset.mem_inter.mp hoj).2
  have he : D.fullSupportOwners∩D.threeFanPairOwners hq i j=
      (D.fullSupportOwners∩D.fanOwners hq i)∪(D.fullSupportOwners∩D.fanOwners hq j) := by
    ext o
    simp only [threeFanPairOwners,Finset.mem_inter,Finset.mem_union]
    tauto
  rw [he,Finset.card_union_of_disjoint hd,D.positive_fan_support_card hq hc hpos i,
    D.positive_fan_support_card hq hc hpos j]

/-- The two resource blocks are sets of original physical owners.
Their sizes, disjointness and complete union are proved, not supplied by
an independently labelled scalar model. -/
theorem two_three_fan_resource_partition (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3)
    (hsmall : D.threeFanArc hq i+D.threeFanArc hq j≤13/25) :
    let K := D.threeFanPairOwners hq i j
    let I := D.fullSupportOwners∩K
    let O := D.fullSupportOwners\K
    I.card=4 ∧ O.card=4 ∧ Disjoint I O ∧ I∪O=D.fullSupportOwners ∧
      1-6*(gapCap : ℝ)≤(∑ o∈I,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+(∑ o∈O,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ∧
      12/25-2*(gapCap : ℝ)≤∑ o∈O,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  dsimp only
  let K := D.threeFanPairOwners hq i j
  let I := D.fullSupportOwners∩K
  let O := D.fullSupportOwners\K
  have hI : I.card=4 := D.threeFanPair_support_card hB hq hc hpos i j hne hi hj
  have hK : K.card=8 := D.threeFanPairOwners_card hB hq hc hpos i j hne hi hj
  have hU : D.fullSupportOwners.card=8 := D.eight_fullSupportOwners_card hs hq hc hpos
  have hIO : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro o hio hoo
    exact (Finset.mem_sdiff.mp hoo).2 (Finset.mem_inter.mp hio).2
  have hIOU : I∪O=D.fullSupportOwners := by
    ext o
    simp only [I,O,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hO : O.card=4 := by
    have h := Finset.card_union_of_disjoint hIO
    rw [hIOU,hU,hI] at h
    omega
  have hsum : (∑ o∈D.fullSupportOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=
      (∑ o∈I,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+(∑ o∈O,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by rw [←hIOU,Finset.sum_union hIO]
  have hall := OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D D.fullSupportOwners ∅
    (by simp : Disjoint D.fullSupportOwners (∅ : Finset (Fin D.B)))
  simp only [hB,hU,hsum] at hall
  norm_num only [Finset.card_empty,Finset.sum_empty,Nat.cast_ofNat,sub_zero] at hall
  have hOK : Disjoint O K := by
    apply Finset.disjoint_left.mpr
    intro o hoo hok
    exact (Finset.mem_sdiff.mp hoo).2 hok
  have hout := OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D O K hOK
  have hKsum : (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=D.threeFanArc hq i+D.threeFanArc hq j :=
    D.threeFanPairOwners_arc hB hq hc hpos i j hne hi hj
  simp only [hB,hO,hK,hKsum] at hout
  norm_num only [Nat.cast_ofNat] at hout
  refine ⟨hI,hO,hIO,hIOU,?_,?_⟩
  · linarith only [hall]
  · linarith only [hout,hsmall]

/-- Every support in a full eight-wheel is one original normal face.
The same star supplies its view demand and phase sum; no phase is chosen
afresh for the two owner groups. -/
theorem eight_wheel_support_envelope_demand (S : OriginStar D)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hd : D.rootDegree=8) (hinj : Function.Injective D.supportOwner)
    {η : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    1≤(∑ o∈D.fullSupportOwners,pricedEnvelope .E U η ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o))+2*η := by
  let hshell := single_deep_shell_neighbors D S hz
  have hface : Fintype.card (Face D S)=8 := by
    rw [←r1_rootDegree_eq_star D S hz,hd]
  have hcount := charge_count D S hshell
  rw [hs] at hcount
  have hsplit := Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsplit
  have hc := charge_card D S
  have hp : Fintype.card (PatchFace D S)=0 := by omega
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := by
    rw [D.centralBoundary_size,hs]
    omega
  have hfalse (f : PatchFace D S) : False := by
    have h : 0<(Finset.univ : Finset (PatchFace D S)).card :=
      Finset.card_pos.mpr ⟨f,Finset.mem_univ _⟩
    rw [Finset.card_univ,hp] at h
    omega
  have hbij := OriginEarStar.NormalOwnerGrouping.chargeEdge_bijective D S hshell hfull
  have howners : D.fullSupportOwners=selectedUsedOwners D S hshell := by
    ext o
    constructor
    · intro ho
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ho
      obtain ⟨c,hc⟩ := hbij.2 i
      exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,by
        change D.supportOwner (chargeEdge D S hshell c)=o
        rw [hc]
        exact hi⟩
    · intro ho
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp ho
      exact Finset.mem_image.mpr ⟨chargeEdge D S hshell c,Finset.mem_univ _,hc⟩
  have hownerInj : Function.Injective (chargeOwner D S hshell) :=
    hinj.comp (chargeEdge_injective D S hshell)
  have hsum : (∑ o∈D.fullSupportOwners,pricedEnvelope .E U η ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o))=
      ∑ c : Charge D S,pricedEnvelope .E U η ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hshell c)) := by
    rw [howners,selectedUsedOwners,Finset.sum_image]
    exact fun _ _ _ _ he=>hownerInj he
  have hcharge (c : Charge D S) : chargeEnvelope D S hshell η c=
      pricedEnvelope .E U η ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hshell c)) := by
    cases c with
    | inl f => rfl
    | inr p => exact (hfalse p.1).elim
  have h := envelope_demand D S hshell hη
  rw [←chargeEnvelope_sum] at h
  simp_rw [hcharge] at h
  rw [hsum]
  exact h

theorem r1_two_three_fans_small_total_impossible (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3)
    (hsmall : D.threeFanArc hq i+D.threeFanArc hq j≤13/25) : False := by
  let K := D.threeFanPairOwners hq i j
  let I := D.fullSupportOwners∩K
  let O := D.fullSupportOwners\K
  obtain ⟨hI,hO,hdis,hunion,hall,hout⟩ :=
    D.two_three_fan_resource_partition hB hs hq hc hpos i j hne hi hj hsmall
  have hprice := DiskCovering.N23.Lower.Geometry.R1TwoClusterPriceInput.finset_envelope_bound I O hI hO
    (a:=(Energy.Analytic.RadialStrictVoronoiCover.arc D)) (fun o _=>D.physical_arc o) hall hout
  have hdemand := D.eight_wheel_support_envelope_demand S hs hz hd
    (D.support_injective_of_positive_fans hq hc hpos)
    (by norm_num : (23/100 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
  have hsum : (∑ o∈D.fullSupportOwners,pricedEnvelope .E U (23/100) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o))=
      (∑ o∈I,pricedEnvelope .E U (23/100) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o))+
      ∑ o∈O,pricedEnvelope .E U (23/100) ((Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    rw [←hunion,Finset.sum_union hdis]
  rw [hsum] at hdemand
  linarith only [hprice,hdemand]

/-- The surviving two-three-fan subdomain must contain a large actual
four-owner arc cluster. A later common-shallow lens theorem can consume
this output; it is not replaced by a surrogate angular interval. -/
theorem r1_two_three_fans_large_total (S : OriginStar D)
    (hB : D.B=14) (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0) (hd : D.rootDegree=8)
    (hpos : ∀ i,0<D.fanLength i)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    (13/25 : ℝ)<D.threeFanArc hq i+D.threeFanArc hq j ∧
      ((13/50 : ℝ)<D.threeFanArc hq i ∨ (13/50 : ℝ)<D.threeFanArc hq j) := by
  have ht : (13/25 : ℝ)<D.threeFanArc hq i+D.threeFanArc hq j := by
    by_contra hn
    exact D.r1_two_three_fans_small_total_impossible S hB hs hz hq hc hd hpos
      i j hne hi hj (le_of_not_gt hn)
  refine ⟨ht,?_⟩
  by_cases hi' : (13/50 : ℝ)<D.threeFanArc hq i
  · exact Or.inl hi'
  · exact Or.inr (by linarith only [ht,le_of_not_gt hi'])

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
