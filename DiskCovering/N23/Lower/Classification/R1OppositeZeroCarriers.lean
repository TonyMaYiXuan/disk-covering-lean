module

public import DiskCovering.N23.Lower.Classification.MixedRimCarrierCapacity
public import DiskCovering.N23.Lower.Classification.NormalCapBudget
public import DiskCovering.N23.Lower.Geometry.MixedCarrierTwoGapPriceInput
public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

/-! Two opposite genuine zero fans on the actual eight-rim are impossible
when B=14.  The original eight indices are retained throughout.  The two
equal-owner transitions vanish, the four mixed transitions use the full
two-variable carrier price, and each of the two E-E transitions uses its
two actual half-circle bounds.  The six surviving owners are proved
distinct from the complete physical support fibers.  Their arc resource
is therefore obtained from the original fourteen-owner partition.

This is independent of the deep-point degree and of the outer-cap count.
It closes one actual subdomain of R1, not the entire R1 parent.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem mixed_support_collision_repeated
    {i j : Fin D.centralBoundary.size} (hne : i≠j)
    (he : D.supportOwner i=D.supportOwner j) :
    D.centralSupportSlot i∈D.centralAngularCycle.repeatedOwners := by
  have hi : i∈D.centralAngularCycle.supportFiber (D.centralSupportSlot i) := by
    apply (D.centralAngularCycle.mem_supportFiber _ _).mpr
    rw [D.centralAngularCycle_support,D.centralSupportSlot_spec]
  have hj : j∈D.centralAngularCycle.supportFiber (D.centralSupportSlot i) := by
    apply (D.centralAngularCycle.mem_supportFiber _ _).mpr
    rw [D.centralAngularCycle_support,D.centralSupportSlot_spec]
    exact he.symm
  have hsub : ({i,j} : Finset (Fin D.centralBoundary.size))⊆
      D.centralAngularCycle.supportFiber (D.centralSupportSlot i) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with hk|hk
    · simpa only [hk] using! hi
    · simpa only [Finset.mem_singleton.mp hk] using! hj
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩

/-- Each true zero fan accounts for one complete repeated support
fiber. With two such fans these are all repeated physical owners. -/
theorem mixedCarrier_two_zero_repeated_image
    (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) (hcard : Z.card=2) :
    Z.image D.centralSupportSlot=D.centralAngularCycle.repeatedOwners := by
  have hsub : Z.image D.centralSupportSlot⊆D.centralAngularCycle.repeatedOwners := by
    intro o ho
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ho
    exact D.zero_support_repeated hq i (hZ i hi)
  have hinj : Set.InjOn D.centralSupportSlot Z := by
    intro i hi j hj he
    exact D.zero_support_injective hq (hZ i hi) (hZ j hj) he
  have hc : (Z.image D.centralSupportSlot).card=2 :=
    (Finset.card_image_iff.mpr hinj).trans hcard
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [hc]
    exact D.centralAngularCycle.actual_repeated_count_le_two)

/-- Erasing the two incoming zero transitions also leaves precisely
one original rim representative of each repeated physical owner. -/
theorem mixedCarrier_two_zero_support_injOn
    (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) (hcard : Z.card=2) :
    Set.InjOn D.supportOwner (D.mixedCarrierActiveTransitions Z) := by
  intro i hi j hj he
  by_contra hne
  have hrep:=D.mixed_support_collision_repeated hne he
  rw [←D.mixedCarrier_two_zero_repeated_image hq Z hZ hcard] at hrep
  obtain ⟨z,hz,hslot⟩:=Finset.mem_image.mp hrep
  have member (k : Fin D.centralBoundary.size)
      (hk : D.supportOwner k=D.supportOwner i) :
      k=previous D.centralBoundary z ∨ k=z := by
    have hm : k∈D.centralAngularCycle.supportFiber (D.centralSupportSlot z) := by
      apply (D.centralAngularCycle.mem_supportFiber _ _).mpr
      rw [D.centralAngularCycle_support,hslot,D.centralSupportSlot_spec]
      exact hk
    rw [D.zero_support_fiber hq z (hZ z hz)] at hm
    exact (Finset.mem_insert.mp hm).imp_right Finset.mem_singleton.mp
  have hdeleted : previous D.centralBoundary z∈D.mixedCarrierZeroTransitions Z :=
    Finset.mem_image.mpr ⟨z,hz,rfl⟩
  have hi' : i=z := (member i rfl).resolve_left (by
    intro h
    exact (Finset.mem_sdiff.mp hi).2 (h.symm ▸ hdeleted))
  have hj' : j=z := (member j he.symm).resolve_left (by
    intro h
    exact (Finset.mem_sdiff.mp hj).2 (h.symm ▸ hdeleted))
  exact hne (hi'.trans hj'.symm)

/-- This resource theorem uses the complete fourteen-owner arc sum;
the same physical owner is never charged twice. -/
theorem b14_mixedCarrier_two_zero_arc_resource
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0)
    (Z : Finset (Fin D.centralBoundary.size))
    (hZ : ∀ i∈Z,D.fanLength i=0) (hcard : Z.card=2) :
    1-8*(gapCap : ℝ)≤
      ∑ i∈D.mixedCarrierActiveTransitions Z,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) := by
  let I:=D.mixedCarrierActiveTransitions Z
  have hI : I.card=6 := by
    dsimp only [I,mixedCarrierActiveTransitions]
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin,D.centralBoundary_size,hs,
      D.mixedCarrierZeroTransitions_card Z,hcard]
  have hinj:=D.mixedCarrier_two_zero_support_injOn hq Z hZ hcard
  let K:=I.image D.supportOwner
  have hK : K.card=6 := (Finset.card_image_iff.mpr hinj).trans hI
  have h:=OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D K ∅ (by simp)
  simp only [hB,hK] at h
  norm_num only [Finset.card_empty,Finset.sum_empty,Nat.cast_ofNat,
    Nat.cast_zero,sub_zero] at h
  have he : (∑ o∈K,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=∑ i∈I,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) := by
    dsimp only [K]
    rw [Finset.sum_image]
    exact fun _ hi _ hj he=>hinj hi hj he
  rw [he] at h
  exact h

private theorem mixedCarrier_unmarked_half_bound
    (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size) (hi : i∉D.mixedCarrierMarked Z)
    {p : Point} (hp : sqDist (D.mixedCarrier Z i) p≤U^2) :
    viewShare (D.mixedCarrier Z i) p≤
      pricedEnvelope .E U 0 ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))/2 := by
  have ht:=D.owner_radius_gt_three (D.supportOwner i)
  have hfar : U<U*(radialT U ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1) := by
    nlinarith only [ht,U_pos]
  have hlower : U*(radialT U ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1)≤
      length (D.mixedCarrier Z i) := by
    rw [D.mixedCarrier_witness Z i hi]
    exact D.rim_outside_witness_radius_lower i
  have h:=disk_center_view_bound U_pos.le hfar hlower hp
  have ht0 : radialT U ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1≠0 := by
    linarith only [ht]
  have hratio : U/(U*(radialT U ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1))=
      1/(radialT U ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1) := by
    field_simp [U_pos.ne',ht0]
  rw [hratio] at h
  have he:=DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.F0_eq_profile
    (D.physical_arc (D.supportOwner i))
  change pricedEnvelope .E U 0 ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))=_ at he
  rw [he]
  convert h using 1
  field_simp [Real.pi_ne_zero]

/-- The two ordinary carriers share the original intervening shallow
point. Their signed turn is bounded by the sum of those two half caps. -/
theorem mixedCarrier_EE_turn_bound
    (Z : Finset (Fin D.centralBoundary.size))
    (i : Fin D.centralBoundary.size)
    (hi : i∉D.mixedCarrierMarked Z)
    (hn : finRotate D.centralBoundary.size i∉D.mixedCarrierMarked Z) :
    D.mixedCarrierTurn Z i≤
      (pricedEnvelope .E U 0 ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))+
        pricedEnvelope .E U 0
          ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (finRotate D.centralBoundary.size i))))/2 := by
  let p:=D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))
  have hp : sqDist (D.mixedCarrier Z i) p≤U^2 := by
    have h:=(D.mixedCarrier_rods Z i).2
    simpa only [mixedCarrierRadius,mixedCarrierFactor,ite_eq_right hi,mul_one] using h
  have hq : sqDist (D.mixedCarrier Z (finRotate D.centralBoundary.size i)) p≤U^2 := by
    have h:=(D.mixedCarrier_rods Z (finRotate D.centralBoundary.size i)).1
    simpa only [mixedCarrierRadius,mixedCarrierFactor,ite_eq_right hn,mul_one] using h
  have hleft:=D.mixedCarrier_unmarked_half_bound Z i hi hp
  have hright:=D.mixedCarrier_unmarked_half_bound Z _ hn hq
  have hl := (le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.turn (D.mixedCarrier Z i) p)).trans_eq
    (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  have hr := (le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.turn p
    (D.mixedCarrier Z (finRotate D.centralBoundary.size i)))).trans_eq
    (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  change DiskCovering.Geometry.Basic.SignedAngle.turn (D.mixedCarrier Z i) p≤
    viewShare (D.mixedCarrier Z i) p at hl
  have hsym : viewShare p (D.mixedCarrier Z (finRotate D.centralBoundary.size i))=
      viewShare (D.mixedCarrier Z (finRotate D.centralBoundary.size i)) p := by
    unfold viewShare
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
  change DiskCovering.Geometry.Basic.SignedAngle.turn p (D.mixedCarrier Z (finRotate D.centralBoundary.size i))≤
    viewShare p (D.mixedCarrier Z (finRotate D.centralBoundary.size i)) at hr
  rw [hsym] at hr
  have he:=DiskCovering.Geometry.Basic.CyclicCarrierWinding.carrier_edge_insert
    (σ:=finRotate D.centralBoundary.size)
    (p:=fun j=>D.center (D.centralBoundary.vertex j)) (c:=D.mixedCarrier Z)
    (fun j=>(D.mixedCarrier_endpoint_dots Z j).1)
    (fun j=>(D.mixedCarrier_endpoint_dots Z j).2) i
  change DiskCovering.Geometry.Basic.SignedAngle.turn (D.mixedCarrier Z i) p+
    DiskCovering.Geometry.Basic.SignedAngle.turn p (D.mixedCarrier Z (finRotate D.centralBoundary.size i))=
      D.mixedCarrierTurn Z i at he
  linarith only [he,hl,hr,hleft,hright]

/-- A cyclic index chart is produced from one original rim position.
It changes no point, face, owner, or arc. -/
def eightRimChart (hs : D.centralShell.card=8)
    (start : Fin D.centralBoundary.size) : Fin 8≃Fin D.centralBoundary.size :=
  (finCongr (D.centralBoundary_size.trans hs).symm).trans
    (Equiv.ofBijective (rotateAt start) (rotateAt_bijective start))

theorem eightRimChart_next (hs : D.centralShell.card=8)
    (start : Fin D.centralBoundary.size) (i : Fin 8) :
    D.eightRimChart hs start (finRotate 8 i)=
      finRotate D.centralBoundary.size (D.eightRimChart hs start i) := by
  let E : Fin 8≃Fin D.centralBoundary.size:=
    finCongr (D.centralBoundary_size.trans hs).symm
  have he : E (finRotate 8 i)=finRotate D.centralBoundary.size (E i) := by
    apply Fin.ext
    change (finRotate 8 i).val=(finRotate D.centralBoundary.size (E i)).val
    simp only [finRotate_val,E,finCongr_apply,Fin.val_cast,D.centralBoundary_size,hs]
  change rotateAt start (E (finRotate 8 i))=
    finRotate D.centralBoundary.size (rotateAt start (E i))
  rw [he,rotateAt_next]

private theorem opposite_zero_chart_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0)
    (C : Fin 8≃Fin D.centralBoundary.size)
    (hnext : ∀ i,C (finRotate 8 i)=finRotate D.centralBoundary.size (C i))
    (h0 : D.fanLength (C 0)=0) (h4 : D.fanLength (C 4)=0) : False := by
  let Z : Finset (Fin D.centralBoundary.size):={C 0,C 4}
  have hprev (i : Fin 8) : C ((finRotate 8).symm i)=previous D.centralBoundary (C i) := by
    apply (finRotate D.centralBoundary.size).injective
    rw [←hnext,Equiv.apply_symm_apply,next_previous]
  have hcard : Z.card=2 := by
    exact Finset.card_pair (fun h=>by have he:=C.injective h;norm_num at he)
  have hZ : ∀ i∈Z,D.fanLength i=0 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi|hi
    · simpa only [hi] using h0
    · simpa only [Finset.mem_singleton.mp hi] using h4
  have hmarked (i : Fin 8) : C i∈D.mixedCarrierMarked Z ↔
      i=0 ∨ i=3 ∨ i=4 ∨ i=7 := by
    rw [D.mem_mixedCarrierMarked,←hnext]
    simp only [Z,Finset.mem_insert,Finset.mem_singleton,C.injective.eq_iff]
    exact (show ∀ i : Fin 8, (i=0 ∨ i=4) ∨ (finRotate 8 i=0 ∨ finRotate 8 i=4) ↔
      i=0 ∨ i=3 ∨ i=4 ∨ i=7 by decide +kernel) i
  have hactive (i : Fin 8) : C i∈D.mixedCarrierActiveTransitions Z ↔ i≠3 ∧ i≠7 := by
    simp only [mixedCarrierActiveTransitions,mixedCarrierZeroTransitions,Z,
      Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.image_insert,
      Finset.image_singleton,←hprev,Finset.mem_insert,Finset.mem_singleton,
      C.injective.eq_iff]
    exact (show ∀ i : Fin 8,
      ¬(i=(finRotate 8).symm 0 ∨ i=(finRotate 8).symm 4) ↔ i≠3 ∧ i≠7
      by decide +kernel) i
  have hp7 : D.supportOwner (C 7)=D.supportOwner (C 0) := by
    have h:=(D.fan_zero_iff_support_repeat hq (C 0)).mp h0
    simpa only [←hprev,show (finRotate 8).symm (0 : Fin 8)=7 by decide] using h
  have hp3 : D.supportOwner (C 3)=D.supportOwner (C 4) := by
    have h:=(D.fan_zero_iff_support_repeat hq (C 4)).mp h4
    simpa only [←hprev,show (finRotate 8).symm (4 : Fin 8)=3 by decide] using h
  let a : Fin 8→ℝ:=fun i=>(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (C i))
  let x : Fin 2→ℝ:=![a 0,a 4]
  let b : Fin 4→ℝ:=![a 1,a 2,a 5,a 6]
  have ha (i : Fin 8) : a i∈physicalDomain U:=D.physical_arc _
  have hx (i : Fin 2) : x i∈physicalDomain U := by fin_cases i <;> exact ha _
  have hb (i : Fin 4) : b i∈physicalDomain U := by fin_cases i <;> exact ha _
  have hresource : 1-8*(gapCap : ℝ)≤(∑ i,x i)+(∑ i,b i) := by
    have h:=D.b14_mixedCarrier_two_zero_arc_resource hB hs hq Z hZ hcard
    let I:=D.mixedCarrierActiveTransitions Z
    have hfilter : (Finset.univ.filter (fun i : Fin D.centralBoundary.size=>i∈I))=I := by
      ext i
      simp
    have he:=Equiv.sum_comp C
      (fun i=>if i∈I then (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) else 0)
    have hright : (∑ i : Fin D.centralBoundary.size,
        if i∈I then (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) else 0)=
        ∑ i∈I,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) := by
      rw [←Finset.sum_filter,hfilter]
    rw [hright] at he
    have hmem (i : Fin 8) : C i∈I ↔ i≠3 ∧ i≠7:=hactive i
    simp_rw [hmem] at he
    norm_num [Fin.sum_univ_succ] at he
    change 1-8*(gapCap : ℝ)≤∑ i∈I,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) at h
    have hxsum : (∑ i,x i)=a 0+a 4 := by
      norm_num [x,Fin.sum_univ_succ]
    have hbsum : (∑ i,b i)=a 1+a 2+a 5+a 6 := by
      norm_num [b,Fin.sum_univ_succ]
      ring
    rw [hxsum,hbsum]
    dsimp only [a]
    linarith only [h,he]
  let t : Fin 8→ℝ:=fun i=>D.mixedCarrierTurn Z (C i)
  have hsum : (∑ i : Fin 8,t i)=1 :=
    (Equiv.sum_comp C (D.mixedCarrierTurn Z)).trans (D.mixedCarrier_winding Z)
  have hz3 : t 3=0 := by
    have h:=D.mixedCarrier_zero_transition hq Z (C 4) (by simp [Z]) h4
    simpa only [t,←hprev,show (finRotate 8).symm (4 : Fin 8)=3 by decide] using h
  have hz7 : t 7=0 := by
    have h:=D.mixedCarrier_zero_transition hq Z (C 0) (by simp [Z]) h0
    simpa only [t,←hprev,show (finRotate 8).symm (0 : Fin 8)=7 by decide] using h
  have hhe0 : t 0≤DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 0) (a 1) := by
    have hi : C 0∈D.mixedCarrierMarked Z:=(hmarked 0).mpr (by simp)
    have hn : finRotate D.centralBoundary.size (C 0)∉D.mixedCarrierMarked Z := by
      rw [←hnext]
      change C 1∉D.mixedCarrierMarked Z
      rw [hmarked]
      decide +kernel
    have h:=D.mixedCarrier_turn_le_capacity Z (C 0)
    rw [D.mixedCarrier_capacity_HE Z _ hi hn,←hnext] at h
    simpa only [t,a,show finRotate 8 (0 : Fin 8)=1 by decide] using h
  have hhe4 : t 4≤DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 4) (a 5) := by
    have hi : C 4∈D.mixedCarrierMarked Z:=(hmarked 4).mpr (by simp)
    have hn : finRotate D.centralBoundary.size (C 4)∉D.mixedCarrierMarked Z := by
      rw [←hnext]
      change C 5∉D.mixedCarrierMarked Z
      rw [hmarked]
      decide +kernel
    have h:=D.mixedCarrier_turn_le_capacity Z (C 4)
    rw [D.mixedCarrier_capacity_HE Z _ hi hn,←hnext] at h
    simpa only [t,a,show finRotate 8 (4 : Fin 8)=5 by decide] using h
  have heh2 : t 2≤DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 4) (a 2) := by
    have hi : C 2∉D.mixedCarrierMarked Z := by rw [hmarked];norm_num
    have hn : finRotate D.centralBoundary.size (C 2)∈D.mixedCarrierMarked Z := by
      rw [←hnext]
      exact (hmarked 3).mpr (by simp)
    have h:=D.mixedCarrier_turn_le_capacity Z (C 2)
    rw [D.mixedCarrier_capacity_EH Z _ hi hn,←hnext,
      show finRotate 8 (2 : Fin 8)=3 by decide,hp3] at h
    exact h
  have heh6 : t 6≤DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 0) (a 6) := by
    have hi : C 6∉D.mixedCarrierMarked Z := by rw [hmarked];norm_num
    have hn : finRotate D.centralBoundary.size (C 6)∈D.mixedCarrierMarked Z := by
      rw [←hnext]
      exact (hmarked 7).mpr (by simp)
    have h:=D.mixedCarrier_turn_le_capacity Z (C 6)
    rw [D.mixedCarrier_capacity_EH Z _ hi hn,←hnext,
      show finRotate 8 (6 : Fin 8)=7 by decide,hp7] at h
    exact h
  have hee1 : t 1≤(pricedEnvelope .E U 0 (a 1)+pricedEnvelope .E U 0 (a 2))/2 := by
    have hi : C 1∉D.mixedCarrierMarked Z := by rw [hmarked];norm_num
    have hn : finRotate D.centralBoundary.size (C 1)∉D.mixedCarrierMarked Z := by
      rw [←hnext]
      change C 2∉D.mixedCarrierMarked Z
      rw [hmarked]
      norm_num
    have h:=D.mixedCarrier_EE_turn_bound Z (C 1) hi hn
    rw [←hnext] at h
    exact h
  have hee5 : t 5≤(pricedEnvelope .E U 0 (a 5)+pricedEnvelope .E U 0 (a 6))/2 := by
    have hi : C 5∉D.mixedCarrierMarked Z := by rw [hmarked];norm_num
    have hn : finRotate D.centralBoundary.size (C 5)∉D.mixedCarrierMarked Z := by
      rw [←hnext]
      change C 6∉D.mixedCarrierMarked Z
      rw [hmarked]
      norm_num
    have h:=D.mixedCarrier_EE_turn_bound Z (C 5) hi hn
    rw [←hnext] at h
    exact h
  have hprice:=DiskCovering.N23.Lower.Geometry.MixedCarrierTwoGapPriceInput.envelope_bound hx hb hresource
  norm_num only [DiskCovering.N23.Lower.Geometry.MixedCarrierTwoGapPriceCertificate.capacity,x,b,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    add_zero] at hprice
  change DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 0) (a 1) +
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 4) (a 2) +
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 4) (a 5) +
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 0) (a 6) +
    (pricedEnvelope .E U 0 (a 1) + (pricedEnvelope .E U 0 (a 2) +
      (pricedEnvelope .E U 0 (a 5) + pricedEnvelope .E U 0 (a 6))))/2 ≤ _ at hprice
  norm_num only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hsum
  change t 0 + (t 1 + (t 2 + (t 3 + (t 4 + (t 5 + (t 6 + t 7)))))) = 1 at hsum
  linarith only [hsum,hz3,hz7,hhe0,hhe4,heh2,heh6,hee1,hee5,hprice]

/-- Public actual-domain consumer.  The two zero fans are separated by
four steps of the original central rim; no carrier or arc premise is
left to the caller. All possible original central triangulations and
outer caps compatible with these hypotheses remain covered. -/
theorem b14_opposite_zero_fans_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0)
    (hopposite : D.fanLength ((finRotate D.centralBoundary.size)^[4] i)=0) : False := by
  let C:=D.eightRimChart hs i
  apply D.opposite_zero_chart_impossible hB hs hq C (D.eightRimChart_next hs i)
  · change D.fanLength ((finRotate D.centralBoundary.size)^[0] i)=0
    rw [Function.iterate_zero_apply]
    exact hi
  · exact hopposite

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
