module

public import DiskCovering.N22.Lower.Residual.ActualSameOwner

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open Compact.RectangleGate DiskCovering.N22.Lower.Residual.RadialBudgets
noncomputable section

private theorem mixed_numerical_budget {B K : ℕ} (hB : B=14) (hK : K=7)
    (s d : Fin K) (hne : s≠d) :
    (∑ i,twoIntercept s d (15327367/100000000) (16079983/50000000)
      (28476747/100000000) i)-2*(1-((B-K : ℕ) : ℝ)*arcCap)-
        (1/5)*(1-(originSmall : ℝ))<1 := by
  subst B
  subst K
  fin_cases s <;> fin_cases d <;>
    first | exact (hne rfl).elim | norm_num [twoIntercept,Fin.sum_univ_succ,arcCap,originSmall]

private theorem two_numerical_budget {B K : ℕ} (hB : B=14) (hK : K=6)
    (l r : Fin K) (hne : l≠r) :
    (∑ i,twoIntercept l r (15477991/50000000) (15477991/50000000)
      (3317149/12500000) i)-(7/4)*(1-((B-K : ℕ) : ℝ)*arcCap)-
        (1/6)*(1-(originSmall : ℝ))<1 := by
  subst B
  subst K
  fin_cases l <;> fin_cases r <;>
    first | exact (hne rfl).elim | norm_num [twoIntercept,Fin.sum_univ_succ,arcCap,originSmall]

namespace StrictVoronoiCover.ActualAngularCycle
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (K arcPartition excess_sum multiplicity_positive nextOwner one_le_sum_ownerWidth ownerWidth previousOwner unique_double_of_one_extra usedOwner)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle I originSite)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def IncidentPair (o : Fin C.cycle.length) (l r : Fin C.K) : Prop :=
  (C.usedOwner l=C.previousOwner o ∧ C.usedOwner r=C.nextOwner o) ∨
  (C.usedOwner r=C.previousOwner o ∧ C.usedOwner l=C.nextOwner o)

theorem incidentPair_domains (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (l r : Fin C.K) (hpair : (IncidentPair C) o l r) :
    ownerDistance (C.arcPartition.usedArc l)≤3 ∧
      ownerDistance (C.arcPartition.usedArc r)≤3 := by
  rcases hpair with ⟨hl,hr⟩ | ⟨hr,hl⟩
  · exact ⟨(incident_used_domain C) o ho l (Or.inl hl),(incident_used_domain C) o ho r (Or.inr hr)⟩
  · exact ⟨(incident_used_domain C) o ho l (Or.inr hl),(incident_used_domain C) o ho r (Or.inl hr)⟩

theorem incidentPair_origin_card (o : Fin C.cycle.length) (l r j : Fin C.K)
    (hpair : (IncidentPair C) o l r) :
    ((originEndpoints C) o j).card=(if j=l then 1 else 0)+(if j=r then 1 else 0) := by
  rcases hpair with ⟨hl,hr⟩ | ⟨hr,hl⟩
  · exact (originEndpoints_card C) o l r j hl hr
  · simpa only [Nat.add_comm] using (originEndpoints_card C) o r l j hr hl

theorem incidentPair_ordinary_card (o : Fin C.cycle.length) (l r j : Fin C.K)
    (hpair : (IncidentPair C) o l r) :
    ((ordinaryEndpoints C) o j).card+(if j=l then 1 else 0)+(if j=r then 1 else 0)=
      2*C.multiplicity j := by
  have h := (ordinary_origin_card C) o j
  rw [(incidentPair_origin_card C) o l r j hpair] at h
  omega

theorem single_other_of_given_double (hk : C.cycle.length=C.K+1)
    (d : Fin C.K) (hd : C.multiplicity d=2) :
    ∀ j : Fin C.K,j≠d → C.multiplicity j=1 := by
  obtain ⟨q,hq,hones⟩ := C.unique_double_of_one_extra hk
  have heq : d=q := by
    by_contra hn
    have h := hones d hn
    omega
  simpa [heq] using hones

theorem singles_other_of_two_doubles (hk : C.cycle.length=C.K+2)
    (l r : Fin C.K) (hne : l≠r) (hl : C.multiplicity l=2) (hr : C.multiplicity r=2) :
    ∀ j : Fin C.K,j≠l → j≠r → C.multiplicity j=1 := by
  intro j hjl hjr
  have hsum : (∑ i : Fin C.K,(C.multiplicity i-1))=2 := by rw [C.excess_sum,hk]; omega
  have hsub : ({l,r,j} : Finset (Fin C.K))⊆Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => Nat.zero_le (C.multiplicity i-1))
  have hlj : l≠j := hjl.symm
  have hrj : r≠j := hjr.symm
  rw [hsum] at h
  simp [hne,hlj,hrj,hl,hr] at h
  have hp := C.multiplicity_positive j
  omega

theorem mixed_radial_impossible (hB : D.B=14) (hk : C.cycle.length=8)
    (hK : C.K=7) (hfull : C.cycle.length=D.I)
    (o : Fin C.cycle.length) (ho : C.cycle.vertex o=D.originSite)
    (double single : Fin C.K) (hne : double≠single)
    (hpair : (IncidentPair C) o double single) (hdouble : C.multiplicity double=2) : False := by
  have hothers := (single_other_of_given_double C) (by omega) double hdouble
  have hsingle := hothers single hne.symm
  have hdomains := (incidentPair_domains C) o ho double single hpair
  have hline (i : Fin C.K) : C.ownerWidth i+2*C.arcPartition.usedArc i+
      (1/5)*(ownerResource C) false o i≤twoIntercept single double
        (15327367/100000000) (16079983/50000000) (28476747/100000000) i := by
    by_cases his : i=single
    · subst i
      have hc := (incidentPair_ordinary_card C) o double single single hpair
      simp [hne.symm,hsingle] at hc
      have hcard : ((ordinaryEndpoints C) o single).card=1 := by omega
      have horigin : ((originEndpoints C) o single).card=1 := by
        simpa [hne.symm] using (incidentPair_origin_card C) o double single single hpair
      have hw := (ownerWidth_le_marked_endpoints C) o ho single
      rw [horigin] at hw
      norm_num at hw
      have hp := (single_marked_angles_priced C) o single hcard hdomains.2
      simp [twoIntercept]
      linarith
    · by_cases hid : i=double
      · subst i
        have hc := (incidentPair_ordinary_card C) o double single double hpair
        simp [hne,hdouble] at hc
        have hcard : ((ordinaryEndpoints C) o double).card=3 := by omega
        have horigin : ((originEndpoints C) o double).card=1 := by
          simpa [hne] using (incidentPair_origin_card C) o double single double hpair
        have hw := (ownerWidth_le_mixed_endpoints C o ho double
          (τ := (0 : ℝ))) (by norm_num) (by norm_num)
        rw [horigin] at hw
        norm_num at hw
        have hp := (mixed_marked_angles_priced C) .mixed (Or.inl rfl) o double hcard hdomains.1
        norm_num [DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixing,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,
          DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixedIntercept] at hp
        simp [twoIntercept,his]
        linarith
      · have hm := hothers i hid
        have hc := (incidentPair_ordinary_card C) o double single i hpair
        simp only [ite_eq_right hid,ite_eq_right his,hm] at hc
        have hcard : ((ordinaryEndpoints C) o i).card=2 := by omega
        have horigin : ((originEndpoints C) o i).card=0 := by
          simpa [hid,his] using (incidentPair_origin_card C) o double single i hpair
        have hw := (ownerWidth_le_marked_endpoints C) o ho i
        rw [horigin] at hw
        norm_num at hw
        have hp := (ordinary_angles_priced C) .mixed o i hcard
        norm_num [DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,
          DiskCovering.N22.Lower.Residual.Classification.RadialFamily.ordinaryIntercept] at hp
        simp only [twoIntercept,ite_eq_right his,ite_eq_right hid]
        linarith
  exact exclude_radial_priced C.arcPartition C.ownerWidth ((ownerResource C) false o)
    (twoIntercept single double (15327367/100000000) (16079983/50000000) (28476747/100000000))
    2 (1/5) (1-(originSmall : ℝ)) (by norm_num) (by norm_num) hline
    C.one_le_sum_ownerWidth ((small_owner_resource C) hfull o)
    (mixed_numerical_budget hB hK single double hne.symm)

theorem two_radial_impossible (hB : D.B=14) (hk : C.cycle.length=8)
    (hK : C.K=6) (hfull : C.cycle.length=D.I)
    (o : Fin C.cycle.length) (ho : C.cycle.vertex o=D.originSite)
    (l r : Fin C.K) (hne : l≠r) (hpair : (IncidentPair C) o l r)
    (hl : C.multiplicity l=2) (hr : C.multiplicity r=2) : False := by
  have hothers := (singles_other_of_two_doubles C) (by omega) l r hne hl hr
  have hdomains := (incidentPair_domains C) o ho l r hpair
  have hmarked (i : Fin C.K) (hin : i=l ∨ i=r) :
      C.ownerWidth i+(7/4)*C.arcPartition.usedArc i+
        (1/6)*(ownerResource C) false o i≤15477991/50000000 := by
    have hc := (incidentPair_ordinary_card C) o l r i hpair
    have horigin := (incidentPair_origin_card C) o l r i hpair
    have hcard : ((ordinaryEndpoints C) o i).card=3 := by
      rcases hin with rfl | rfl <;> simp [hne,hne.symm,hl,hr] at hc <;> omega
    have hcount : ((originEndpoints C) o i).card=1 := by
      rcases hin with rfl | rfl <;> simpa [hne,hne.symm] using horigin
    have hT : ownerDistance (C.arcPartition.usedArc i)≤3 := by
      rcases hin with rfl | rfl
      · exact hdomains.1
      · exact hdomains.2
    have hw := (ownerWidth_le_mixed_endpoints C o ho i
      (τ := (1/5 : ℝ))) (by norm_num) (by norm_num)
    rw [hcount] at hw
    norm_num at hw
    have hp := (mixed_marked_angles_priced C) .two (Or.inr rfl) o i hcard hT
    norm_num [DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixing,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixedIntercept] at hp
    linarith
  have hline (i : Fin C.K) : C.ownerWidth i+(7/4)*C.arcPartition.usedArc i+
      (1/6)*(ownerResource C) false o i≤twoIntercept l r
        (15477991/50000000) (15477991/50000000) (3317149/12500000) i := by
    by_cases hil : i=l
    · simpa only [twoIntercept,ite_eq_left hil] using hmarked i (Or.inl hil)
    · by_cases hir : i=r
      · simpa only [twoIntercept,ite_eq_right hil,ite_eq_left hir] using hmarked i (Or.inr hir)
      · have hm := hothers i hil hir
        have hc := (incidentPair_ordinary_card C) o l r i hpair
        simp only [ite_eq_right hil,ite_eq_right hir,hm] at hc
        have hcard : ((ordinaryEndpoints C) o i).card=2 := by omega
        have horigin : ((originEndpoints C) o i).card=0 := by
          simpa [hil,hir] using (incidentPair_origin_card C) o l r i hpair
        have hw := (ownerWidth_le_marked_endpoints C) o ho i
        rw [horigin] at hw
        norm_num at hw
        have hp := (ordinary_angles_priced C) .two o i hcard
        norm_num [DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,
          DiskCovering.N22.Lower.Residual.Classification.RadialFamily.ordinaryIntercept] at hp
        simp only [twoIntercept,ite_eq_right hil,ite_eq_right hir]
        linarith
  exact exclude_radial_priced C.arcPartition C.ownerWidth ((ownerResource C) false o)
    (twoIntercept l r (15477991/50000000) (15477991/50000000) (3317149/12500000))
    (7/4) (1/6) (1-(originSmall : ℝ)) (by norm_num) (by norm_num) hline
    C.one_le_sum_ownerWidth ((small_owner_resource C) hfull o)
    (two_numerical_budget hB hK l r hne)

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Residual.Classification
