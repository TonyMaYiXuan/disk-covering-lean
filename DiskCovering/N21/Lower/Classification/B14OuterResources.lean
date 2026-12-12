module

public import DiskCovering.N21.Lower.Classification.B13OuterResources
public import DiskCovering.N21.Lower.Classification.OuterCapFour

@[expose] public section

/-!
The five forbidden B14 cap roles and the four-step fan are obtained
from actual once-counted owner arcs. No capacity, rod, or independent
angle-budget premise is supplied by the cap extraction.
-/

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.N21.Lower.Classification.Capacity DiskCovering.N21.Lower.Classification.OuterArcResources
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

private theorem sum_cast_six {n : ℕ} (h : n=6) (f : Fin n → ℝ) :
    (∑ i : Fin 6,f (Fin.cast h.symm i))=∑ i,f i := by
  subst n
  rfl

theorem b14_six_owner_count (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) : C.K=6 := by
  have h := C.b14_resource_pairs hR hB
  unfold DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed14 at h
  omega

private theorem b14_arc_coarse (hR : R≤(upperRadius : ℝ)) (o : Fin D.B) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) o≤(B14Outer.Data.A : ℝ) := by
  exact (D.arc_lt_cap hR o).le.trans
    (by norm_num [boundaryArcCap,B14Outer.Data.A])

private theorem b14_group_single (hK : C.K=6) (hk : C.cycle.length=6)
    (j : Fin C.K) : C.groupKind j=.single := by
  have hu := C.all_unique_of_K_eq_length (hK.trans hk.symm) j
  simp only [groupKind,hu,ite_eq_left]

private theorem b14_single_domain (hR : R≤(upperRadius : ℝ))
    (hK : C.K=6) (hk : C.cycle.length=6) (i : Fin 6) :
    capacityDomain .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwnerCast hK i)) := by
  have h := C.group_capacity_domain hR (Fin.cast hK.symm i)
  simpa only [C.b14_group_single hK hk,usedOwnerCast] using h

private theorem b14_single_cover (hR : R≤(upperRadius : ℝ))
    (hK : C.K=6) (hk : C.cycle.length=6) :
    1≤∑ i : Fin 6,capacity .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwnerCast hK i)) := by
  have h := C.actual_ordinary_capacity hR
  simp_rw [C.b14_group_single hK hk] at h
  have he := sum_cast_six hK (fun i=>capacity .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner i)))
  simpa only [usedOwnerCast] using he.symm.le.trans' h

/-- Every original short cap of size three or four has exactly the
resource role checked by the corresponding literal scalar certificate. -/
theorem b14_forbidden_cap (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6)
    (E : Finset (Fin D.B)) (hE : E.card=3 ∨ E.card=4)
    (hcap : (∑ o∈E,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(B14Outer.Data.C4 : ℝ))
    (hselected : (E∩C.supportOwners).card≤2)
    (hbad : E.card=4 ∨ (E∩C.supportOwners).card<2) : False := by
  classical
  have hK := C.b14_six_owner_count hR hB hk
  let f := C.usedOwnerCast hK
  let a : Fin 6 → ℝ := fun i=>(Energy.Analytic.RadialStrictVoronoiCover.arc D) (f i)
  let S := DiskCovering.N21.Lower.Classification.OuterArcResources.inside f E
  let selected := (E∩C.supportOwners).card
  let removed := E.card-2
  have hS : S.card=selected := by
    dsimp only [S]
    rw [DiskCovering.N21.Lower.Classification.OuterArcResources.inside_card f (C.usedOwnerCast_injective hK),
      C.usedOwnerCast_image hK]
  have hr : removed=1 ∨ removed=2 := by
    dsimp [removed]
    omega
  have hb : removed=2 ∨ selected<2 := by
    dsimp [removed,selected]
    omega
  obtain ⟨j,hjcount,hjreq⟩ := DiskCovering.N21.Lower.Classification.B14Outer.cap_roles_complete removed selected hr hselected hb
  let q : Fin 6 := ⟨j.val,by omega⟩
  have hcard : S.card=B14Outer.Data.insideCount q := hS.trans hjcount.symm
  have hout := DiskCovering.N21.Lower.Classification.OuterArcResources.outside_resource f (C.usedOwnerCast_injective hK)
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (B14Outer.Data.A : ℝ) (B14Outer.Data.C4 : ℝ) E
    (b14_arc_coarse (D := D) hR) (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D) hcap
  have hcount : (8-(removed+2-selected))+E.card=8+selected := by
    dsimp [removed,selected] at *
    omega
  have hcountR : ((8-(removed+2-selected) : ℕ) : ℝ)=
      (14 : ℝ)-(E.card : ℝ)-6+(S.card : ℝ) := by
    have h : ((8-(removed+2-selected) : ℕ) : ℝ)+(E.card : ℝ)=
        8+(selected : ℝ) := by exact_mod_cast hcount
    rw [hS]
    linarith
  have hout' : (B14Outer.Data.outsideRequired q : ℝ)≤
      ∑ i∈Finset.univ \ S,a i := by
    rw [show B14Outer.Data.outsideRequired q=
      1-B14Outer.Data.C4-((8-(removed+2-selected) : ℕ) : ℚ)*B14Outer.Data.A
      from hjreq]
    push_cast
    rw [hcountR]
    have hBR : (D.B : ℝ)=14 := by exact_mod_cast hB
    simpa only [hBR, Nat.cast_ofNat, S, a] using hout
  exact DiskCovering.N21.Lower.Classification.B14Outer.exclude_role q a S hcard
    (C.b14_single_domain hR hK hk) hout' (C.b14_single_cover hR hK hk)

/-- A four-step original fan contains five original owner arcs and just
the two endpoint support owners. Its true six-rod footprint is C6. -/
theorem b14_four_step_fan_impossible (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6)
    (E : Finset (Fin D.B)) (hE : E.card=5)
    (hcap : (∑ o∈E,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(B14Outer.Data.C6 : ℝ))
    (hselected : (E∩C.supportOwners).card=2) : False := by
  classical
  have hK := C.b14_six_owner_count hR hB hk
  let f := C.usedOwnerCast hK
  let a : Fin 6 → ℝ := fun i=>(Energy.Analytic.RadialStrictVoronoiCover.arc D) (f i)
  let S := DiskCovering.N21.Lower.Classification.OuterArcResources.inside f E
  have hS : S.card=2 := by
    dsimp only [S]
    rw [DiskCovering.N21.Lower.Classification.OuterArcResources.inside_card f (C.usedOwnerCast_injective hK),
      C.usedOwnerCast_image hK,hselected]
  have hout := DiskCovering.N21.Lower.Classification.OuterArcResources.outside_resource f (C.usedOwnerCast_injective hK)
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (B14Outer.Data.A : ℝ) (B14Outer.Data.C6 : ℝ) E
    (b14_arc_coarse (D := D) hR) (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D) hcap
  have hout' : (B14Outer.Data.outsideRequired 5 : ℝ)≤
      ∑ i∈Finset.univ \ S,a i := by
    rw [DiskCovering.N21.Lower.Classification.B14Outer.large_fan_role.2]
    push_cast
    have hBR : (D.B : ℝ)=14 := by exact_mod_cast hB
    have hER : (E.card : ℝ)=5 := by exact_mod_cast hE
    have hSR : ((DiskCovering.N21.Lower.Classification.OuterArcResources.inside f E).card : ℝ)=2 := by
      exact_mod_cast hS
    norm_num only [hBR,hER,hSR,Nat.cast_ofNat] at hout
    exact hout
  exact DiskCovering.N21.Lower.Classification.B14Outer.exclude_role 5 a S (hS.trans DiskCovering.N21.Lower.Classification.B14Outer.large_fan_role.1.symm)
    (C.b14_single_domain hR hK hk) hout' (C.b14_single_cover hR hK hk)

/-- The actual four-owner cap extracted from a physical BB chord is
impossible in every support-incidence role. -/
theorem b14_four_cap_impossible (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) (E : C.FourOwnerCap) : False :=
  C.b14_forbidden_cap hR hB hk E.owners (Or.inr (E.owners_card hB))
    E.actual_arc_sum.le (E.supported_card_le_two hB) (Or.inl (E.owners_card hB))

theorem b14_three_cap_support_card (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) (E : C.ThreeOwnerCap) :
    (E.owners∩C.supportOwners).card=2 := by
  have hle := E.supported_card_le_two (Or.inr hB)
  by_contra hn
  apply C.b14_forbidden_cap hR hB hk E.owners (Or.inl (E.owners_card (Or.inr hB)))
    E.actual_arc_sum.le hle
  exact Or.inr (by omega)

theorem b14_three_cap_endpoints_supported (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) (E : C.ThreeOwnerCap) :
    E.first∈C.supportOwners ∧
      D.boundary.next (D.boundary.next E.first)∈C.supportOwners := by
  classical
  let P : Finset (Fin D.B) := {E.first,D.boundary.next (D.boundary.next E.first)}
  have hsub : E.owners∩C.supportOwners⊆P := by
    intro o ho
    have hm := (Finset.mem_inter.mp ho).1
    rw [E.owners_eq (Or.inr hB)] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | hm | rfl
    · simp [P]
    · exact False.elim (E.middle_unused (hm ▸ (Finset.mem_inter.mp ho).2))
    · simp [P]
  have hP : P.card≤2 := Finset.card_le_two
  have heq : E.owners∩C.supportOwners=P :=
    Finset.eq_of_subset_of_card_le hsub
      (hP.trans_eq (C.b14_three_cap_support_card hR hB hk E).symm)
  have hfirst : E.first ∈ P := Finset.mem_insert_self _ _
  have hlast : D.boundary.next (D.boundary.next E.first) ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [← heq] at hfirst hlast
  exact ⟨(Finset.mem_inter.mp hfirst).2, (Finset.mem_inter.mp hlast).2⟩

end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle

