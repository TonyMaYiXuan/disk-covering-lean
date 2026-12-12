module

public import DiskCovering.N22.Lower.Classification.MarkedCapacity
public import DiskCovering.N22.Lower.Classification.SmallVertexCapacity

@[expose] public section

/-! A short actual cycle vertex can be marked regardless of which site
was selected to cover the origin. This strengthens the one-interior-site
parents to a strict lower bound on every cycle-vertex radius. -/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (blend length length_le_of_sq_le length_vsub_triangle vsmul vsub)

open Geometry.UnitDiskVoronoi Geometry.Wheel.RelativeBoundaryAngle Geometry.CentralPatch.DiskRayCone
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem small_edge_owner_distance (i : Fin C.cycle.length)
    (hsmall : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U ∨ length (C.edgeEnd i)≤DiskCovering.N22.Lower.Residual.U) :
    DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)≤3 := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have rods := C.outside_witness_rods i
  have hswap (p q : Point) : sqDist p q=sqDist q p := by dsimp [sqDist]; ring
  have hw : length (C.outsideWitness i)≤2*DiskCovering.N22.Lower.Residual.U := by
    rcases hsmall with hs | hs
    · have hd := length_le_of_sq_le (p := vsub (C.outsideWitness i) (C.edgeStart i)) hu.le
        (show sqDist (C.outsideWitness i) (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U^2 by
          rw [hswap]; exact rods.1)
      have ht := length_vsub_triangle (C.outsideWitness i) (C.edgeStart i) (0,0)
      simp only [vsub,sub_zero] at ht
      change length (C.outsideWitness i)≤
        length (vsub (C.outsideWitness i) (C.edgeStart i))+length (C.edgeStart i) at ht
      linarith
    · have hd := length_le_of_sq_le (p := vsub (C.outsideWitness i) (C.edgeEnd i)) hu.le
        (show sqDist (C.outsideWitness i) (C.edgeEnd i)≤DiskCovering.N22.Lower.Residual.U^2 by
          rw [hswap]; exact rods.2.1)
      have ht := length_vsub_triangle (C.outsideWitness i) (C.edgeEnd i) (0,0)
      simp only [vsub,sub_zero] at ht
      change length (C.outsideWitness i)≤
        length (vsub (C.outsideWitness i) (C.edgeEnd i))+length (C.edgeEnd i) at ht
      linarith
  have hd := length_le_of_sq_le
    (p := vsub (C.supportOwnerPoint i) (C.outsideWitness i)) hu.le rods.2.2
  have ht := length_vsub_triangle (C.supportOwnerPoint i) (C.outsideWitness i) (0,0)
  simp only [vsub,sub_zero] at ht
  change length (C.supportOwnerPoint i)≤
    length (vsub (C.supportOwnerPoint i) (C.outsideWitness i))+length (C.outsideWitness i) at ht
  have hlow := D.ownerDistance_mul_le_length (C.support i).owner
  change DiskCovering.N22.Lower.Residual.U*DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)≤
    length (C.supportOwnerPoint i) at hlow
  nlinarith

theorem small_vertex_incident_bounds (i : Fin C.cycle.length)
    (hi : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U) :
    DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i))≤3 ∧
      DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i))≤3 := by
  refine ⟨C.small_edge_owner_distance (C.previous i) (Or.inr ?_),
    C.small_edge_owner_distance i (Or.inl hi)⟩
  simpa only [edgeEnd,C.next_previous,edgeStart] using hi

theorem short_marked_edge_cap (i : Fin C.cycle.length)
    (hsmall : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U ∨ length (C.edgeEnd i)≤DiskCovering.N22.Lower.Residual.U)
    {t «λ» u : ℝ} (ht0 : 0≤t) (ht1 : t≤1) («hλ» : 0<«λ»)
    (hpoint : blend t (C.edgeStart i) (C.edgeEnd i)=vsmul «λ» (boundaryPoint u)) :
    Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap
      (Geometry.Rod.AngularSegment.segmentCapCenter (C.edgeStart i) (C.edgeEnd i)
        (Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness i)))
      (DiskCovering.N22.Lower.Residual.capacity .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)) u := by
  have hu : 0≤DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have rods := C.outside_witness_rods i
  have hp := Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu (C.outside_witness_avoids_origin i) rods.1
  have hq := Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk hu (C.outside_witness_avoids_origin i) rods.2.1
  have hwidth : Real.arcsin (1/(DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1))+
      Real.arccos ((DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1)/2)=
      2*Real.pi*DiskCovering.N22.Lower.Residual.capacity .markedSingle ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
    dsimp [DiskCovering.N22.Lower.Residual.capacity]
    field_simp [Real.pi_ne_zero]
  rcases hsmall with hs | hs
  · exact Geometry.Rod.AngularSegment.segment_cap hp hq ht0 ht1 «hλ» hpoint
      (C.outside_endpoint_origin_angle i rods.1 hs)
      (C.outside_endpoint_free_angle i rods.2.1) (by linarith)
  · exact Geometry.Rod.AngularSegment.segment_cap hp hq ht0 ht1 «hλ» hpoint
      (C.outside_endpoint_free_angle i rods.1)
      (C.outside_endpoint_origin_angle i rods.2.1 hs) hwidth.le

theorem short_representative_incident (j : Fin C.K) (hj : C.multiplicity j=1)
    (i : Fin C.cycle.length) (hi : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U)
    (howner : C.usedOwner j=C.previousOwner i ∨ C.usedOwner j=C.nextOwner i) :
    length (C.edgeStart (C.representativeEdge j))≤DiskCovering.N22.Lower.Residual.U ∨
      length (C.edgeEnd (C.representativeEdge j))≤DiskCovering.N22.Lower.Residual.U := by
  rcases howner with hp | hn
  · have he := C.edge_eq_representative_of_single hj hp.symm
    right
    rw [← he]
    simpa only [edgeEnd,C.next_previous,edgeStart] using hi
  · have he := C.edge_eq_representative_of_single hj hn.symm
    left
    rwa [← he]

theorem short_single_owner_cap (j : Fin C.K) (hj : C.multiplicity j=1)
    (i : Fin C.cycle.length) (hi : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U)
    (howner : C.usedOwner j=C.previousOwner i ∨ C.usedOwner j=C.nextOwner i) :
    C.HasOwnerCap j .markedSingle := by
  refine ⟨Geometry.Rod.AngularSegment.segmentCapCenter (C.edgeStart (C.representativeEdge j))
      (C.edgeEnd (C.representativeEdge j))
      (Geometry.CentralPatch.DiskRayCone.phase (C.outsideWitness (C.representativeEdge j))),
    Geometry.Rod.AngularSegment.segmentCapCenter_mem _ _ _,C.marked_single_capacity_mem (C.usedOwner j),?_⟩
  intro e he t «λ» u ht0 ht1 «hλ» hp
  have heq := C.edge_eq_representative_of_single hj he
  rw [heq] at hp
  simpa only [C.representativeEdge_owner,arcPartition] using C.short_marked_edge_cap
    (C.representativeEdge j) (C.short_representative_incident j hj i hi howner) ht0 ht1 «hλ» hp

/-- The short-point argument spends the two actual incident owner arcs,
including when the short vertex is not the selected origin-covering site. -/
theorem thirteen_small_incident_same (hB : D.B=13) (i : Fin C.cycle.length)
    (hi : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U) : C.previousOwner i=C.nextOwner i := by
  classical
  by_contra hdiff
  have hT := C.small_vertex_incident_bounds i hi
  have hl := Residual.IncidentOwnerBound.incident_arc_lt
    (D.physical_capacity_domain (C.previousOwner i)) hT.1
  have hr := Residual.IncidentOwnerBound.incident_arc_lt
    (D.physical_capacity_domain (C.nextOwner i)) hT.2
  let S : Finset (Fin D.B) := {C.previousOwner i,C.nextOwner i}
  have hS : S.card=2 := by simp [S,hdiff]
  have hsumS : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.previousOwner i)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.nextOwner i) := by
    simp [S,hdiff]
  have hcomp : (Finset.univ\S).card=11 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hS,hB]
  have hrest : (∑ o∈Finset.univ\S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤11*(boundaryArcCap:ℝ) := by
    calc
      _ ≤ ∑ _o∈Finset.univ\S,(boundaryArcCap:ℝ) :=
        Finset.sum_le_sum (fun o _ => (D.arc_lt_cap o).le)
      _ = _ := by simp [hcomp]
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _),(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D),hsumS] at hrest
  norm_num [boundaryArcCap] at hrest
  linarith

theorem short_all_single_marked_capacity (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (hi : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U) :
    ∃ j l : Fin C.K,j≠l ∧
      (∀ q : Fin C.K,DiskCovering.N22.Lower.Residual.capacityDomain
        (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q)
        (C.arcPartition.usedArc q)) ∧
      1≤∑ q : Fin C.K,DiskCovering.N22.Lower.Residual.capacity
        (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q)
        (C.arcPartition.usedArc q) := by
  classical
  obtain ⟨j,hj⟩ := C.support_owner_used (C.previous i)
  obtain ⟨l,hl⟩ := C.support_owner_used i
  have hne : j≠l := by
    intro he
    apply C.equal_count_incident_different hcount i
    exact hj.symm.trans ((congrArg C.usedOwner he).trans hl)
  have hones := C.multiplicity_one_of_equal_count hcount
  have hT := C.small_vertex_incident_bounds i hi
  have hcj := C.short_single_owner_cap j (hones j) i hi (Or.inl hj)
  have hcl := C.short_single_owner_cap l (hones l) i hi (Or.inr hl)
  have hTj : DiskCovering.N22.Lower.Residual.ownerDistance (C.arcPartition.usedArc j)≤3 := by
    change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))≤3
    rw [hj]
    exact hT.1
  have hTl : DiskCovering.N22.Lower.Residual.ownerDistance (C.arcPartition.usedArc l)≤3 := by
    change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner l))≤3
    rw [hl]
    exact hT.2
  refine ⟨j,l,hne,?_,?_⟩
  · intro q
    refine ⟨(D.physical_capacity_domain _).1,(D.physical_capacity_domain _).2,?_⟩
    intro hm
    by_cases hqj : q=j
    · simpa [hqj] using hTj
    · by_cases hql : q=l
      · simpa [hql] using hTl
      · simp [Residual.RoleConsumers.twoMarked,hqj,hql] at hm
  · apply C.capacity_of_owner_caps
    intro q
    by_cases hqj : q=j
    · subst q
      simpa [Residual.RoleConsumers.twoMarked] using hcj
    · by_cases hql : q=l
      · subst q
        simpa [Residual.RoleConsumers.twoMarked,hqj] using hcl
      · simpa only [Residual.RoleConsumers.twoMarked,ite_eq_right hqj,ite_eq_right hql] using
          C.single_owner_cap q (hones q)

theorem same_double_fiber_at_vertex (j : Fin C.K) (hj : C.multiplicity j=2)
    (i : Fin C.cycle.length) (howner : C.usedOwner j=C.nextOwner i)
    (hsame : C.previousOwner i=C.nextOwner i) :
    ∀ e : Fin C.cycle.length,(C.support e).owner=C.usedOwner j →
      C.cycle.vertex i∈(C.support e).outside.val := by
  classical
  have hsub : ({C.previous i,i}:Finset (Fin C.cycle.length))⊆C.supportFiber j := by
    intro e he
    rcases Finset.mem_insert.mp he with he | he
    · subst e
      exact (C.mem_supportFiber _ _).mpr (hsame.trans howner.symm)
    · have he' := Finset.mem_singleton.mp he
      subst e
      exact (C.mem_supportFiber _ _).mpr howner.symm
  have hpair : ({C.previous i,i}:Finset (Fin C.cycle.length)).card=2 := by
    simp [C.previous_ne_self i]
  have heq : ({C.previous i,i}:Finset (Fin C.cycle.length))=C.supportFiber j := by
    apply Finset.eq_of_subset_of_card_le hsub
    change C.multiplicity j≤({C.previous i,i}:Finset (Fin C.cycle.length)).card
    rw [hj,hpair]
  intro e he
  have hmem := (C.mem_supportFiber e j).mpr he
  rw [← heq] at hmem
  rcases Finset.mem_insert.mp hmem with he' | he'
  · subst e
    rw [(C.support (C.previous i)).outside_eq]
    simp only [C.next_previous]
    simp
  · have he'' := Finset.mem_singleton.mp he'
    subst e
    rw [(C.support i).outside_eq]
    simp

theorem short_same_double_owner_cap (j : Fin C.K) (hj : C.multiplicity j=2)
    (i : Fin C.cycle.length) (hi : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U)
    (howner : C.usedOwner j=C.nextOwner i)
    (hsame : C.previousOwner i=C.nextOwner i) : C.HasOwnerCap j .markedDouble := by
  have hT := (C.small_vertex_incident_bounds i hi).2
  rw [← howner] at hT
  have hwidth := Geometry.CentralPatch.MarkedLensCone.aperture_mem
    (D.ownerDistance_ge_eleven_quarters (C.usedOwner j)) hT
  rw [DiskCovering.N22.Lower.Classification.StrictVoronoiCover.markedDouble_aperture] at hwidth
  refine ⟨Geometry.CentralPatch.DiskRayCone.center (D.center (D.boundary.owner (C.usedOwner j))),
    Geometry.CentralPatch.DiskRayCone.center_mem _,hwidth,?_⟩
  intro e he t «λ» u ht0 ht1 «hλ» hp
  have hmem := C.same_double_fiber_at_vertex j hj i howner hsame e he
  have hx : length (D.center (C.cycle.vertex i))≤DiskCovering.N22.Lower.Residual.U := hi
  simpa only [he,arcPartition] using
    C.small_edge_ray_cap e (C.cycle.vertex i) hx hmem ht0 ht1 «hλ» hp

theorem short_same_double_marked_capacity (hcount : C.cycle.length=C.K+1)
    (i : Fin C.cycle.length) (hi : length (C.edgeStart i)≤DiskCovering.N22.Lower.Residual.U)
    (hsame : C.previousOwner i=C.nextOwner i) :
    ∃ j : Fin C.K,
      (∀ q : Fin C.K,DiskCovering.N22.Lower.Residual.capacityDomain
        (Residual.RoleConsumers.oneMarked j .markedDouble q) (C.arcPartition.usedArc q)) ∧
      1≤∑ q : Fin C.K,DiskCovering.N22.Lower.Residual.capacity
        (Residual.RoleConsumers.oneMarked j .markedDouble q) (C.arcPartition.usedArc q) := by
  classical
  obtain ⟨j,hj,hones⟩ := C.unique_double_of_one_extra hcount
  obtain ⟨l,hl⟩ := C.support_owner_used i
  have hl2 := C.same_incident_multiplicity i l hl hsame
  have hlj : l=j := by
    by_contra hne
    have hh := hones l hne
    omega
  subst l
  have hcap := C.short_same_double_owner_cap j hj i hi hl hsame
  have hT : DiskCovering.N22.Lower.Residual.ownerDistance (C.arcPartition.usedArc j)≤3 := by
    change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j))≤3
    rw [hl]
    exact (C.small_vertex_incident_bounds i hi).2
  refine ⟨j,?_,?_⟩
  · intro q
    refine ⟨(D.physical_capacity_domain _).1,(D.physical_capacity_domain _).2,?_⟩
    intro hm
    by_cases hq : q=j
    · simpa [hq] using hT
    · simp [Residual.RoleConsumers.oneMarked,hq] at hm
  · apply C.capacity_of_owner_caps
    intro q
    by_cases hq : q=j
    · subst q
      simpa [Residual.RoleConsumers.oneMarked] using hcap
    · simpa only [Residual.RoleConsumers.oneMarked,ite_eq_right hq] using
        C.single_owner_cap q (hones q hq)

private theorem short_seven_excluded {B K : ℕ} (a : DiskCovering.N22.Lower.Residual.ArcPartition B K)
    (hB : B=14) (hK : K=7) (j l : Fin K) (hne : j≠l)
    (hd : ∀ q,DiskCovering.N22.Lower.Residual.capacityDomain
      (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q) (a.usedArc q))
    (hc : 1≤∑ q,DiskCovering.N22.Lower.Residual.capacity
      (Residual.RoleConsumers.twoMarked j l .markedSingle .markedSingle q) (a.usedArc q)) :
    False := by
  subst B
  subst K
  exact Residual.RoleConsumers.b14_seven_excluded_at a j l hne hd hc

private theorem short_same_excluded {B K : ℕ} (a : DiskCovering.N22.Lower.Residual.ArcPartition B K)
    (hB : B=13) (hK : K=7) (j : Fin K)
    (hd : ∀ q,DiskCovering.N22.Lower.Residual.capacityDomain
      (Residual.RoleConsumers.oneMarked j .markedDouble q) (a.usedArc q))
    (hc : 1≤∑ q,DiskCovering.N22.Lower.Residual.capacity
      (Residual.RoleConsumers.oneMarked j .markedDouble q) (a.usedArc q)) : False := by
  subst B
  subst K
  exact Residual.RoleConsumers.b13_eight_seven_excluded_at a j hd hc

theorem cycle_vertex_gt_U_of_thirteen_eight (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) : DiskCovering.N22.Lower.Residual.U<length (C.edgeStart i) := by
  by_contra! hi
  have hsame := C.thirteen_small_incident_same hB i hi
  have hc := C.actual_scalar_census
  unfold Residual.CountClassification.Survives at hc
  have hcases : C.K=7 ∨ C.K=8 := by omega
  rcases hcases with hK | hK
  · obtain ⟨j,hd,hcap⟩ := C.short_same_double_marked_capacity (by omega) i hi hsame
    exact short_same_excluded C.arcPartition hB hK j hd hcap
  · exact C.equal_count_incident_different (by omega) i hsame

theorem cycle_vertex_gt_U_of_fourteen_seven (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : DiskCovering.N22.Lower.Residual.U<length (C.edgeStart i) := by
  by_contra! hi
  have hc := C.actual_scalar_census
  unfold Residual.CountClassification.Survives at hc
  have hK : C.K=7 := by omega
  obtain ⟨j,l,hne,hd,hcap⟩ := C.short_all_single_marked_capacity (by omega) i hi
  exact short_seven_excluded C.arcPartition hB hK j l hne hd hcap

theorem cycle_vertex_far_of_thirteen_eight (hB : D.B=13) (hk : C.cycle.length=8)
    (i : Fin C.cycle.length) : D.rho<length (C.edgeStart i) :=
  D.rho_lt_U.trans (C.cycle_vertex_gt_U_of_thirteen_eight hB hk i)

theorem cycle_vertex_far_of_fourteen_seven (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) : D.rho<length (C.edgeStart i) :=
  D.rho_lt_U.trans (C.cycle_vertex_gt_U_of_fourteen_seven hB hk i)

end StrictVoronoiCover.ActualAngularCycle


end
end DiskCovering.N22.Lower.Classification
