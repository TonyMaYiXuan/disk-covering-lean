module

public import DiskCovering.N22.Lower.Classification.SupportMultiplicity
public import DiskCovering.N22.Lower.Classification.MarkedIncidentBridge

@[expose] public section

/-!
The marked role alternatives are attached to actual support fibers.  The
two incident edges are distinct; seven single owners therefore give two
different marked single owners.  With one extra edge, the two possible
incident-owner identities give the marked-double or marked-single role.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem three_le_length : 3 ≤ C.cycle.length := by
  apply C.cycle.length_ge_three
  · intro i hi
    exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 (i,i) hi rfl
  · intro i j hij hji
    exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 (i,j) hij hji

theorem next_ne_self (i : Fin C.cycle.length) : finRotate C.cycle.length i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val] at hv
  have hn := C.three_le_length
  have hi := i.isLt
  by_cases hlt : i.val+1 < C.cycle.length
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : i.val+1=C.cycle.length := by omega
    rw [heq, Nat.mod_self] at hv
    omega

theorem previous_ne_self (i : Fin C.cycle.length) : C.previous i ≠ i := by
  intro h
  have hn := C.next_previous i
  rw [h] at hn
  exact C.next_ne_self i hn

theorem same_incident_multiplicity (i : Fin C.cycle.length) (j : Fin C.K)
    (hj : C.usedOwner j=C.nextOwner i)
    (hsame : C.previousOwner i=C.nextOwner i) : 2 ≤ C.multiplicity j := by
  have hsub : ({C.previous i,i} : Finset (Fin C.cycle.length)) ⊆ C.supportFiber j := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · apply (C.mem_supportFiber _ _).mpr
      exact hsame.trans hj.symm
    · have he' := Finset.mem_singleton.mp he
      subst e
      exact (C.mem_supportFiber _ _).mpr hj.symm
  have h := Finset.card_le_card hsub
  simpa [C.previous_ne_self i, multiplicity] using h

theorem equal_count_incident_different (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) : C.previousOwner i ≠ C.nextOwner i := by
  intro h
  exact C.previous_ne_self i ((C.owners_injective_of_equal_count hcount) h)

/-- The two marked single roles in the all-single case. -/
theorem all_single_marked_roles (hcount : C.cycle.length=C.K)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite) :
    ∃ j l : Fin C.K, j≠l ∧
      C.usedOwner j=C.previousOwner i ∧ C.usedOwner l=C.nextOwner i ∧
      DiskCovering.N22.Lower.Residual.ownerDistance (C.arcPartition.usedArc j) ≤ 3 ∧
      DiskCovering.N22.Lower.Residual.ownerDistance (C.arcPartition.usedArc l) ≤ 3 ∧
      ∀ q : Fin C.K, C.multiplicity q=1 := by
  obtain ⟨j,hj⟩ := C.support_owner_used (C.previous i)
  obtain ⟨l,hl⟩ := C.support_owner_used i
  have hne : j≠l := by
    intro heq
    have howners : C.previousOwner i=C.nextOwner i :=
      hj.symm.trans ((congrArg C.usedOwner heq).trans hl)
    exact C.equal_count_incident_different hcount i howners
  refine ⟨j,l,hne,hj,hl,?_,?_,C.multiplicity_one_of_equal_count hcount⟩
  · change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ≤ 3
    rw [hj]
    exact C.previousOwner_marked i hi
  · change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner l)) ≤ 3
    rw [hl]
    exact C.nextOwner_marked i hi

/-- The double role is the same actual owner at the two incident edges. -/
theorem same_double_marked_roles (hcount : C.cycle.length=C.K+1)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (hsame : C.previousOwner i=C.nextOwner i) :
    ∃ j : Fin C.K, C.multiplicity j=2 ∧
      C.usedOwner j=C.nextOwner i ∧
      DiskCovering.N22.Lower.Residual.ownerDistance (C.arcPartition.usedArc j) ≤ 3 ∧
      ∀ q : Fin C.K, q≠j → C.multiplicity q=1 := by
  obtain ⟨j,hj2,hothers⟩ := C.unique_double_of_one_extra hcount
  obtain ⟨l,hl⟩ := C.support_owner_used i
  have hl2 := C.same_incident_multiplicity i l hl hsame
  have hlj : l=j := by
    by_contra hne
    have h := hothers l hne
    omega
  subst l
  refine ⟨j,hj2,hl,?_,hothers⟩
  change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ≤ 3
  rw [hl]
  exact C.nextOwner_marked i hi

/-- If the two incident owners differ, at least one is single; its physical
arc carries J and the unique double owner carries G. -/
theorem different_double_marked_roles (hcount : C.cycle.length=C.K+1)
    (i : Fin C.cycle.length) (hi : C.cycle.vertex i=D.originSite)
    (hdiff : C.previousOwner i≠C.nextOwner i) :
    ∃ repeated marked : Fin C.K, repeated≠marked ∧
      C.multiplicity repeated=2 ∧ C.multiplicity marked=1 ∧
      DiskCovering.N22.Lower.Residual.ownerDistance (C.arcPartition.usedArc marked) ≤ 3 ∧
      (C.usedOwner marked=C.previousOwner i ∨ C.usedOwner marked=C.nextOwner i) ∧
      ∀ q : Fin C.K, q≠repeated → C.multiplicity q=1 := by
  obtain ⟨j,hj2,hothers⟩ := C.unique_double_of_one_extra hcount
  obtain ⟨l,hl⟩ := C.support_owner_used (C.previous i)
  obtain ⟨r,hr⟩ := C.support_owner_used i
  by_cases hlj : l=j
  · have hrj : r≠j := by
      intro heq
      apply hdiff
      exact hl.symm.trans ((congrArg C.usedOwner (hlj.trans heq.symm)).trans hr)
    refine ⟨j,r,hrj.symm,hj2,hothers r hrj,?_,Or.inr hr,hothers⟩
    change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner r)) ≤ 3
    rw [hr]
    exact C.nextOwner_marked i hi
  · refine ⟨j,l,Ne.symm hlj,hj2,hothers l hlj,?_,Or.inl hl,hothers⟩
    change DiskCovering.N22.Lower.Residual.ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner l)) ≤ 3
    rw [hl]
    exact C.previousOwner_marked i hi

theorem origin_on_of_full_budget (hcount : D.B+C.cycle.length=22) :
    C.OriginOnCycle := by
  have hk := C.length_le_interior_sites
  have hBI := D.boundary_add_interior
  have hm := D.within_budget
  change C.cycle.length ≤ D.I at hk
  have hI : C.cycle.length=D.I := by omega
  exact C.origin_on_of_exhaustion hI

theorem thirteen_nine_origin_on (hB : D.B=13) (hk : C.cycle.length=9) :
    C.OriginOnCycle := C.origin_on_of_full_budget (by omega)

theorem fourteen_eight_origin_on (hB : D.B=14) (hk : C.cycle.length=8) :
    C.OriginOnCycle := C.origin_on_of_full_budget (by omega)

/-- The nine-cycle at B13 cannot have nine distinct support owners: the
two actual marked incident edges are forced both equal and unequal. -/
theorem thirteen_nine_owner_count (hB : D.B=13) (hk : C.cycle.length=9) : C.K ≤ 8 := by
  by_contra hnot
  have hKk := C.used_count_le_edges
  have hK : C.K=9 := by omega
  obtain ⟨i,hi⟩ := C.thirteen_nine_origin_on hB hk
  have heq := C.thirteen_incident_same hB i hi
  exact C.equal_count_incident_different (by omega) i heq

theorem thirteen_eight_single_origin_off
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8) :
    D.originSite ∉ C.cycleVertices := by
  intro hmem
  obtain ⟨i,hi⟩ := (C.mem_cycleVertices _).mp hmem
  have heq := C.thirteen_incident_same hB i hi
  exact C.equal_count_incident_different (by omega) i heq

theorem thirteen_eight_single_complete_count
    (hB : D.B=13) (hk : C.cycle.length=8) (hK : C.K=8) :
    D.I=9 ∧ D.m=22 ∧ D.interiorSites=insert D.originSite C.cycleVertices := by
  have hoff := C.thirteen_eight_single_origin_off hB hk hK
  have hlt := C.length_lt_interior_of_origin_off hoff
  have hBI := D.boundary_add_interior
  have hm := D.within_budget
  have hI : D.I=9 := by omega
  exact ⟨hI,by omega,C.one_remaining_interior (by omega) hoff⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
