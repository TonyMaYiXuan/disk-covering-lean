module

public import DiskCovering.N23.Lower.Classification.MixedRimCarrierHH
public import DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceInput

@[expose] public section

/-! The original eight-rim with two real zero fans at separation two
has contracted incidence H,H,E,E,E,E. The H-H turn uses the actual
shared shallow point, all mixed turns use their full two-arc bounds,
and all normal turns use their original shared-point half profiles.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem two_step_zero_chart_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0)
    (C : Fin 8≃Fin D.centralBoundary.size)
    (hnext : ∀ i,C (finRotate 8 i)=finRotate D.centralBoundary.size (C i))
    (h0 : D.fanLength (C 0)=0) (h2 : D.fanLength (C 2)=0) : False := by
  let Z : Finset (Fin D.centralBoundary.size):={C 0,C 2}
  have hprev (i : Fin 8) : C ((finRotate 8).symm i)=previous D.centralBoundary (C i) := by
    apply (finRotate D.centralBoundary.size).injective
    rw [←hnext,Equiv.apply_symm_apply,next_previous]
  have hcard : Z.card=2 := by
    exact Finset.card_pair (fun h=>by have he:=C.injective h;norm_num at he)
  have hZ : ∀ i∈Z,D.fanLength i=0 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi|hi
    · simpa only [hi] using h0
    · simpa only [Finset.mem_singleton.mp hi] using h2
  have hmarked (i : Fin 8) : C i∈D.mixedCarrierMarked Z ↔
      i=0 ∨ i=1 ∨ i=2 ∨ i=7 := by
    rw [D.mem_mixedCarrierMarked,←hnext]
    simp only [Z,Finset.mem_insert,Finset.mem_singleton,C.injective.eq_iff]
    exact (show ∀ j : Fin 8,
      (j=0 ∨ j=2) ∨ (finRotate 8 j=0 ∨ finRotate 8 j=2) ↔
        j=0 ∨ j=1 ∨ j=2 ∨ j=7 by decide +kernel) i
  have hactive (i : Fin 8) : C i∈D.mixedCarrierActiveTransitions Z ↔ i≠1 ∧ i≠7 := by
    simp only [mixedCarrierActiveTransitions,mixedCarrierZeroTransitions,Z,
      Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.image_insert,
      Finset.image_singleton,←hprev,Finset.mem_insert,Finset.mem_singleton,
      C.injective.eq_iff]
    exact (show ∀ j : Fin 8,
      ¬(j=(finRotate 8).symm 0 ∨ j=(finRotate 8).symm 2) ↔
        j≠1 ∧ j≠7 by decide +kernel) i
  have hp7 : D.supportOwner (C 7)=D.supportOwner (C 0) := by
    have h:=(D.fan_zero_iff_support_repeat hq (C 0)).mp h0
    simpa only [←hprev,show (finRotate 8).symm (0 : Fin 8)=7 by decide] using h
  have hp1 : D.supportOwner (C 1)=D.supportOwner (C 2) := by
    have h:=(D.fan_zero_iff_support_repeat hq (C 2)).mp h2
    simpa only [←hprev,show (finRotate 8).symm (2 : Fin 8)=1 by decide] using h
  let a : Fin 8→ℝ:=fun i=>(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (C i))
  let x : Fin 2→ℝ:=![a 0,a 2]
  let b : Fin 2→ℝ:=![a 3,a 6]
  let c : Fin 2→ℝ:=![a 4,a 5]
  have ha (i : Fin 8) : a i∈physicalDomain U:=D.physical_arc _
  have hx (i : Fin 2) : x i∈physicalDomain U := by fin_cases i <;> exact ha _
  have hb (i : Fin 2) : b i∈physicalDomain U := by fin_cases i <;> exact ha _
  have hc (i : Fin 2) : c i∈physicalDomain U := by fin_cases i <;> exact ha _
  have hresource : 1-8*(gapCap : ℝ)≤(∑ i,x i)+(∑ i,b i)+(∑ i,c i) := by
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
    have hmem (i : Fin 8) : C i∈I ↔ i≠1 ∧ i≠7:=hactive i
    simp_rw [hmem] at he
    norm_num [Fin.sum_univ_succ] at he
    change 1-8*(gapCap : ℝ)≤∑ i∈I,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) at h
    have hxsum : (∑ i,x i)=a 0+a 2 := by norm_num [x,Fin.sum_univ_succ]
    have hbsum : (∑ i,b i)=a 3+a 6 := by norm_num [b,Fin.sum_univ_succ]
    have hcsum : (∑ i,c i)=a 4+a 5 := by norm_num [c,Fin.sum_univ_succ]
    rw [hxsum,hbsum,hcsum]
    dsimp only [a]
    linarith only [h,he]
  let t : Fin 8→ℝ:=fun i=>D.mixedCarrierTurn Z (C i)
  have hsum : (∑ i : Fin 8,t i)=1 :=
    (Equiv.sum_comp C (D.mixedCarrierTurn Z)).trans (D.mixedCarrier_winding Z)
  have hz1 : t 1=0 := by
    have h:=D.mixedCarrier_zero_transition hq Z (C 2) (by simp [Z]) h2
    simpa only [t,←hprev,show (finRotate 8).symm (2 : Fin 8)=1 by decide] using h
  have hz7 : t 7=0 := by
    have h:=D.mixedCarrier_zero_transition hq Z (C 0) (by simp [Z]) h0
    simpa only [t,←hprev,show (finRotate 8).symm (0 : Fin 8)=7 by decide] using h
  have hhh0 : t 0≤(basicCapacity .G U (a 0)+basicCapacity .G U (a 2))/2 := by
    have hi : C 0∈D.mixedCarrierMarked Z:=(hmarked 0).mpr (by simp)
    have hn : finRotate D.centralBoundary.size (C 0)∈D.mixedCarrierMarked Z := by
      rw [←hnext]
      exact (hmarked 1).mpr (by simp)
    have h:=D.mixedCarrier_HH_turn_bound Z (C 0) hi hn
    rw [←hnext,show finRotate 8 (0 : Fin 8)=1 by decide,hp1] at h
    exact h
  have hhe2 : t 2≤DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 2) (a 3) := by
    have hi : C 2∈D.mixedCarrierMarked Z:=(hmarked 2).mpr (by simp)
    have hn : finRotate D.centralBoundary.size (C 2)∉D.mixedCarrierMarked Z := by
      rw [←hnext]
      change C 3∉D.mixedCarrierMarked Z
      rw [hmarked]
      norm_num
    have h:=D.mixedCarrier_turn_le_capacity Z (C 2)
    rw [D.mixedCarrier_capacity_HE Z _ hi hn,←hnext] at h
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
  have normal_turn (k : Fin 8) (hk : k=3 ∨ k=4 ∨ k=5) :
      t k≤(pricedEnvelope .E U 0 (a k)+
        pricedEnvelope .E U 0 (a (finRotate 8 k)))/2 := by
    have hi : C k∉D.mixedCarrierMarked Z := by
      rw [hmarked]
      rcases hk with rfl|rfl|rfl <;> norm_num
    have hn : finRotate D.centralBoundary.size (C k)∉D.mixedCarrierMarked Z := by
      rw [←hnext,hmarked]
      rcases hk with rfl|rfl|rfl <;> decide +kernel
    have h:=D.mixedCarrier_EE_turn_bound Z (C k) hi hn
    rw [←hnext] at h
    exact h
  have hee3:=normal_turn 3 (by simp)
  have hee4:=normal_turn 4 (by simp)
  have hee5:=normal_turn 5 (by simp)
  norm_num only [show finRotate 8 (3 : Fin 8)=4 by decide,
    show finRotate 8 (4 : Fin 8)=5 by decide,
    show finRotate 8 (5 : Fin 8)=6 by decide] at hee3 hee4 hee5
  have hprice:=DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceInput.envelope_bound hx hb hc hresource
  norm_num only [DiskCovering.N23.Lower.Geometry.MixedCarrierTwoStepPriceCertificate.capacity,x,b,c,
    Matrix.cons_val_zero,Matrix.cons_val_succ] at hprice
  norm_num only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hsum
  change t 0+(t 1+(t 2+(t 3+(t 4+(t 5+(t 6+t 7))))))=1 at hsum
  change (basicCapacity .G U (a 0)+basicCapacity .G U (a 2))/2+
    DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 2) (a 3)+DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity.HE (a 0) (a 6)+
    (pricedEnvelope .E U 0 (a 3)+pricedEnvelope .E U 0 (a 6))/2+
    pricedEnvelope .E U 0 (a 4)+pricedEnvelope .E U 0 (a 5)≤4999/5000 at hprice
  linarith only [hsum,hz1,hz7,hhh0,hhe2,heh6,hee3,hee4,hee5,hprice]

theorem b14_two_step_zero_fans_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0)
    (htwo : D.fanLength ((finRotate D.centralBoundary.size)^[2] i)=0) : False := by
  let C:=D.eightRimChart hs i
  apply D.two_step_zero_chart_impossible hB hs hq C (D.eightRimChart_next hs i)
  · change D.fanLength ((finRotate D.centralBoundary.size)^[0] i)=0
    rw [Function.iterate_zero_apply]
    exact hi
  · exact htwo

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
