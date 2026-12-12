module

public import DiskCovering.N22.Lower.Classification.MarkedCapacity
public import DiskCovering.N22.Lower.Residual.ScalarCensusGate
public import DiskCovering.Proof.CaseCover

@[expose] public section

/-!
Actual Voronoi discharge of all eleven scalar D2/D4 roles.

The same physical support fiber determines multiplicity, marking, capacity,
the scalar line and the original boundary arc.  The exhaustive finite
composition checker leaves only the four explicitly named radial roles.
-/

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover reduce_strict_cover)
open Root (radius)
open DiskCovering.Proof (NoStrictCover StrictCaseCover)
open Geometry.Basic (length)

open scoped BigOperators

noncomputable section

inductive ParentCase where
  | d1 | d2 | d3 | d4

namespace StrictVoronoiCover.ActualAngularCycle
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (HasOwnerCap K arcPartition capacity_of_owner_caps cycleVertices excess_sum four_parent_counts marked_double_owner_cap_of_incident marked_single_owner_cap_of_incident multiplicity_positive multiplicity_sum nextOwner nextOwner_marked previous previousOwner previousOwner_marked repeated_owner_cap same_incident_multiplicity single_owner_cap support_owner_used thirteen_incident_same usedOwner)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle I originSite physical_capacity_domain)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem multiplicity_le_excess (j : Fin C.K) :
    C.multiplicity j ≤ C.cycle.length-C.K+1 := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin C.K => C.multiplicity i-1)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [C.excess_sum] at h
  have hp := C.multiplicity_positive j
  omega

theorem repeated_marked_owner_cap (j : Fin C.K) :
    C.HasOwnerCap j .markedRepeated := by
  simpa only [HasOwnerCap,capacity] using C.repeated_owner_cap j

theorem incident_used_domain (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K)
    (hj : C.usedOwner j=C.previousOwner o ∨ C.usedOwner j=C.nextOwner o) :
    ownerDistance (C.arcPartition.usedArc j) ≤ 3 := by
  change ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.usedOwner j)) ≤ 3
  rcases hj with hj | hj
  · rw [hj]
    exact C.previousOwner_marked o ho
  · rw [hj]
    exact C.nextOwner_marked o ho

theorem d2_scalar_capacity (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K)
    (hj : C.usedOwner j=C.nextOwner o)
    (hsame : C.previousOwner o=C.nextOwner o) :
    1 ≤ ∑ i : Fin C.K, capacity (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind C.multiplicity j i)
      (C.arcPartition.usedArc i) := by
  apply C.capacity_of_owner_caps
  intro i
  by_cases hij : i=j
  · subst i
    by_cases hm : C.multiplicity j=2
    · simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind,hm] using
        C.marked_double_owner_cap_of_incident j hm o ho hj hsame
    · simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind,hm] using (repeated_marked_owner_cap C) j
  · by_cases hm : C.multiplicity i=1
    · simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind,hij,hm] using C.single_owner_cap i hm
    · simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind,hij,hm] using C.repeated_owner_cap i

theorem d2_scalar_domains (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K)
    (hj : C.usedOwner j=C.nextOwner o) :
    ∀ i,capacityDomain (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind C.multiplicity j i)
      (C.arcPartition.usedArc i) := by
  intro i
  have hp := D.physical_capacity_domain (C.usedOwner i)
  refine ⟨hp.1,hp.2,?_⟩
  intro hmark
  by_cases hij : i=j
  · subst i
    exact (incident_used_domain C) o ho j (Or.inr hj)
  · unfold DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind at hmark
    simp only [ite_eq_right hij] at hmark
    split_ifs at hmark <;> simp at hmark

/-- All K6/K7 D2 fibers, including the triple and quadruple marked owner,
are actually excluded.  Neither the support ordering nor its phase is an
input to the scalar finite checker. -/
theorem d2_scalar_impossible (hB : D.B=13) (hk : C.cycle.length=9)
    (hK : C.K=6 ∨ C.K=7) (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite)
    (hsame : C.previousOwner o=C.nextOwner o) : False := by
  obtain ⟨j,hj⟩ := C.support_owner_used o
  have hmj := C.same_incident_multiplicity o j hj hsame
  have hbound (i : Fin C.K) : C.multiplicity i<5 := by
    have h := (multiplicity_le_excess C) i
    rcases hK with hK | hK <;> omega
  have hsum : (∑ i : Fin C.K,C.multiplicity i)=9 := by rw [C.multiplicity_sum,hk]
  have hb := DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2budget hK C.multiplicity j C.multiplicity_positive hsum hbound hmj
  have hdomain := (d2_scalar_domains C) o ho j hj
  have hcycle := (d2_scalar_capacity C) o ho j hj hsame
  have hp : (0 : ℝ) ≤ DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2price C.multiplicity j := by
    unfold DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2price
    split_ifs <;> norm_num
  have hs := priced_sum_le C.arcPartition.usedArc
    (fun i => capacity (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2kind C.multiplicity j i) (C.arcPartition.usedArc i))
    (fun i => (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2intercept C.multiplicity j i : ℝ))
    (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2price C.multiplicity j : ℝ)
    (1-((D.B-C.K : ℕ) : ℝ)*arcCap) hp C.arcPartition.used_sum_lower
    (fun i => DiskCovering.N22.Lower.Residual.ScalarCensusGate.d2line C.multiplicity j i _ (hdomain i))
  have hterm : ((D.B-C.K : ℕ) : ℝ) = ((13-C.K : ℕ) : ℝ) := by rw [hB]
  rw [hterm] at hs
  linarith

/-- In the actual B=13 geometry, the two incident owners are already equal. -/
theorem d2_scalar_impossible_of_actual (hB : D.B=13) (hk : C.cycle.length=9)
    (hK : C.K=6 ∨ C.K=7) (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) : False :=
  (d2_scalar_impossible C) hB hk hK o ho (C.thirteen_incident_same hB o ho)

theorem incident_indices_same (o : Fin C.cycle.length) (l r : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o)
    (hlr : l=r) : C.previousOwner o=C.nextOwner o := by
  exact hl.symm.trans ((congrArg C.usedOwner hlr).trans hr)

theorem incident_indices_multiplicity (o : Fin C.cycle.length) (l r : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o) :
    l=r → 2≤C.multiplicity l := by
  intro h
  exact C.same_incident_multiplicity o l (by simpa [h] using hr)
    ((incident_indices_same C) o l r hl hr h)

theorem d4_scalar_capacity (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (l r : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o) :
    1 ≤ ∑ i : Fin C.K,capacity (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind C.multiplicity l r i)
      (C.arcPartition.usedArc i) := by
  apply C.capacity_of_owner_caps
  intro i
  by_cases hm : C.multiplicity i=1
  · by_cases hin : i=l ∨ i=r
    · have howner : C.usedOwner i=C.previousOwner o ∨ C.usedOwner i=C.nextOwner o := by
        rcases hin with rfl | rfl
        · exact Or.inl hl
        · exact Or.inr hr
      simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind,hm,hin] using
        C.marked_single_owner_cap_of_incident i hm o ho howner
    · simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind,hm,hin] using C.single_owner_cap i hm
  · by_cases hM : l=r ∧ i=l ∧ C.multiplicity i=2
    · have howner : C.usedOwner i=C.nextOwner o := by rw [hM.2.1,hM.1]; exact hr
      have hsame := (incident_indices_same C) o l r hl hr hM.1
      rcases hM with ⟨hlr,hil,hm2⟩
      subst i
      subst l
      simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind,hm,hm2] using
        C.marked_double_owner_cap_of_incident r hm2 o ho howner hsame
    · by_cases hin : i=l ∨ i=r
      · simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind,hm,hM,hin] using (repeated_marked_owner_cap C) i
      · simpa [DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind,hm,hM,hin] using C.repeated_owner_cap i

theorem d4_scalar_domains (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (l r : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o) :
    ∀ i,capacityDomain (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind C.multiplicity l r i)
      (C.arcPartition.usedArc i) := by
  intro i
  have hp := D.physical_capacity_domain (C.usedOwner i)
  refine ⟨hp.1,hp.2,?_⟩
  intro hmark
  by_cases hin : i=l ∨ i=r
  · apply (incident_used_domain C) o ho i
    rcases hin with rfl | rfl
    · exact Or.inl hl
    · exact Or.inr hr
  · have hil : i≠l := fun h => hin (Or.inl h)
    have hir : i≠r := fun h => hin (Or.inr h)
    unfold DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind at hmark
    split_ifs at hmark <;> simp_all

/-- The seven scalar D4 incident roles are discharged on the actual cycle.
The only possible survivors are exactly the three radial role predicates. -/
theorem d4_radial_remaining (hB : D.B=14) (hk : C.cycle.length=8)
    (hK : C.K=6 ∨ C.K=7) (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (l r : Fin C.K)
    (hl : C.usedOwner l=C.previousOwner o) (hr : C.usedOwner r=C.nextOwner o) :
    DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4radial C.multiplicity l r := by
  by_contra hscalar
  have hsame := (incident_indices_multiplicity C) o l r hl hr
  have hbound (i : Fin C.K) : C.multiplicity i<4 := by
    have h := (multiplicity_le_excess C) i
    rcases hK with hK | hK <;> omega
  have hsum : (∑ i : Fin C.K,C.multiplicity i)=8 := by rw [C.multiplicity_sum,hk]
  have hb := DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4budget hK C.multiplicity l r
    C.multiplicity_positive hsum hbound hsame hscalar
  have hdomain := (d4_scalar_domains C) o ho l r hl hr
  have hcycle := (d4_scalar_capacity C) o ho l r hl hr
  have hp : (0 : ℝ) ≤ DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4price l r := by
    unfold DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4price
    split_ifs <;> norm_num
  have hs := priced_sum_le C.arcPartition.usedArc
    (fun i => capacity (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4kind C.multiplicity l r i) (C.arcPartition.usedArc i))
    (fun i => (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4intercept C.multiplicity l r i : ℝ))
    (DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4price l r : ℝ)
    (1-((D.B-C.K : ℕ) : ℝ)*arcCap) hp C.arcPartition.used_sum_lower
    (fun i => DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4line C.multiplicity l r i hsame _ (hdomain i))
  have hterm : ((D.B-C.K : ℕ) : ℝ) = ((14-C.K : ℕ) : ℝ) := by rw [hB]
  rw [hterm] at hs
  linarith

def parentCase : ParentCase → Prop
  | .d1 => D.B=13 ∧ D.I=9 ∧ C.cycle.length=8 ∧ 7≤C.K ∧ C.K≤8 ∧
      D.originSite∉C.cycleVertices
  | .d2 => D.B=13 ∧ D.I=9 ∧ C.cycle.length=9 ∧ C.K=8 ∧
      ∃ i : Fin C.cycle.length, C.cycle.vertex i=D.originSite ∧
        C.previousOwner i=C.nextOwner i
  | .d3 => D.B=14 ∧ D.I=8 ∧ C.cycle.length=7 ∧ C.K=7 ∧
      D.originSite∉C.cycleVertices
  | .d4 => D.B=14 ∧ D.I=8 ∧ C.cycle.length=8 ∧ 6≤C.K ∧ C.K≤7 ∧
      ∃ o : Fin C.cycle.length, C.cycle.vertex o=D.originSite ∧
        ∃ l r : Fin C.K, C.usedOwner l=C.previousOwner o ∧
          C.usedOwner r=C.nextOwner o ∧ DiskCovering.N22.Lower.Residual.ScalarCensusGate.d4radial C.multiplicity l r

/-- Actual parent-count classification after the scalar D2/D4 transport.
The remaining D2 case has exactly eight owners; D4 retains only its
explicit radial roles. -/
theorem refined_parent_counts :
    (parentCase C) .d1 ∨ (parentCase C) .d2 ∨ (parentCase C) .d3 ∨ (parentCase C) .d4 := by
  rcases C.four_parent_counts with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · rcases h2 with ⟨hB,hI,hk,hlo,hhi,i,hi,hsame⟩
    have hK : C.K=8 := by
      by_contra hn
      have hsmall : C.K=6 ∨ C.K=7 := by omega
      exact (d2_scalar_impossible_of_actual C) hB hk hsmall i hi
    exact Or.inr (Or.inl ⟨hB,hI,hk,hK,i,hi,hsame⟩)
  · exact Or.inr (Or.inr (Or.inl h3))
  · rcases h4 with ⟨hB,hI,hk,hlo,hhi,o,ho⟩
    have hK : C.K=6 ∨ C.K=7 := by omega
    obtain ⟨l,hl⟩ := C.support_owner_used (C.previous o)
    obtain ⟨r,hr⟩ := C.support_owner_used o
    exact Or.inr (Or.inr (Or.inr ⟨hB,hI,hk,hlo,hhi,o,ho,l,r,hl,hr,
      (d4_radial_remaining C) hB hk hK o ho l r hl hr⟩))

end StrictVoronoiCover.ActualAngularCycle

abbrev SupportedCover := Σ D : StrictVoronoiCover, D.ActualAngularCycle

def ParentRealization (ρ : ℝ) (k : ParentCase) (model : SupportedCover) : Prop :=
  model.1.rho = ρ ∧ (StrictVoronoiCover.ActualAngularCycle.parentCase model.2) k

theorem actual_case_cover : StrictCaseCover 22 radius ParentRealization := by
  intro c r hc hr
  obtain ⟨D, hrD⟩ := reduce_strict_cover hc hr
  obtain ⟨C⟩ := D.actual_angular_cycle_exists
  rcases (StrictVoronoiCover.ActualAngularCycle.refined_parent_counts C) with h | h | h | h
  · exact ⟨D.rho, .d1, ⟨D, C⟩, hrD, D.rho_lt, rfl, h⟩
  · exact ⟨D.rho, .d2, ⟨D, C⟩, hrD, D.rho_lt, rfl, h⟩
  · exact ⟨D.rho, .d3, ⟨D, C⟩, hrD, D.rho_lt, rfl, h⟩
  · exact ⟨D.rho, .d4, ⟨D, C⟩, hrD, D.rho_lt, rfl, h⟩

theorem no_strict_cover_of_parent_exclusion
    (exclude : ∀ ρ k model, ρ < radius → ParentRealization ρ k model → False) :
    NoStrictCover 22 radius :=
  actual_case_cover.no_strict_cover exclude

end
end DiskCovering.N22.Lower.Residual.Classification
