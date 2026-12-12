module

public import DiskCovering.N22.Lower.Classification.OriginRoles
public import DiskCovering.N22.Lower.Residual.ScalarReduction

@[expose] public section

/-!
Multiplicity counts the actual edges carrying each physical owner.  These
fibers partition the selected cycle; in particular their cardinalities sum
to its actual length.  The one-extra-edge case has precisely one double
owner, with no assumed consecutivity of its two edges.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)

open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def supportFiber (j : Fin C.K) : Finset (Fin C.cycle.length) :=
  Finset.univ.filter (fun i => (C.support i).owner=C.usedOwner j)

def multiplicity (j : Fin C.K) : ℕ := (C.supportFiber j).card

theorem mem_supportFiber (i : Fin C.cycle.length) (j : Fin C.K) :
    i ∈ C.supportFiber j ↔ (C.support i).owner=C.usedOwner j := by
  simp [supportFiber]

theorem multiplicity_positive (j : Fin C.K) : 1 ≤ C.multiplicity j := by
  have hpos : 0 < (C.supportFiber j).card := by
    obtain ⟨i,hi⟩ := C.usedOwner_has_support j
    exact Finset.card_pos.mpr ⟨i, (C.mem_supportFiber i j).mpr hi⟩
  exact hpos

theorem supportFiber_disjoint {i j : Fin C.K} (hij : i ≠ j) :
    Disjoint (C.supportFiber i) (C.supportFiber j) := by
  apply Finset.disjoint_left.mpr
  intro e hei hej
  exact hij (C.usedOwner_injective
    (((C.mem_supportFiber e i).mp hei).symm.trans ((C.mem_supportFiber e j).mp hej)))

theorem multiplicity_sum : (∑ j : Fin C.K, C.multiplicity j)=C.cycle.length := by
  classical
  have hcard (j : Fin C.K) : C.multiplicity j =
      ∑ i : Fin C.cycle.length, if (C.support i).owner=C.usedOwner j then (1 : ℕ) else 0 := by
    rw [multiplicity, supportFiber, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hrow (i : Fin C.cycle.length) :
      (∑ j : Fin C.K, if (C.support i).owner=C.usedOwner j then (1 : ℕ) else 0)=1 := by
    obtain ⟨j,hj⟩ := C.support_owner_used i
    have hiff (k : Fin C.K) : (C.support i).owner=C.usedOwner k ↔ k=j := by
      constructor
      · intro h
        exact C.usedOwner_injective (h.symm.trans hj.symm)
      · rintro rfl
        exact hj.symm
    simp only [hiff]
    simp
  calc
    (∑ j : Fin C.K, C.multiplicity j) =
        ∑ j : Fin C.K, ∑ i : Fin C.cycle.length,
          if (C.support i).owner=C.usedOwner j then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun j _ => hcard j)
    _ = ∑ i : Fin C.cycle.length, ∑ j : Fin C.K,
          if (C.support i).owner=C.usedOwner j then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _i : Fin C.cycle.length, (1 : ℕ) :=
      Finset.sum_congr rfl (fun i _ => hrow i)
    _ = C.cycle.length := by simp

theorem excess_sum : (∑ j : Fin C.K, (C.multiplicity j-1))=C.cycle.length-C.K := by
  have hsplit : (∑ j : Fin C.K, C.multiplicity j) =
      C.K + ∑ j : Fin C.K, (C.multiplicity j-1) := by
    calc
      _ = ∑ j : Fin C.K, (1+(C.multiplicity j-1)) := by
        apply Finset.sum_congr rfl
        intro j _
        have h := C.multiplicity_positive j
        omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [C.multiplicity_sum] at hsplit
  omega

theorem multiplicity_one_of_equal_count (hcount : C.cycle.length=C.K)
    (j : Fin C.K) : C.multiplicity j=1 := by
  have hsum := C.excess_sum
  rw [hcount, Nat.sub_self] at hsum
  have hle : C.multiplicity j-1 ≤ ∑ k : Fin C.K, (C.multiplicity k-1) :=
    Finset.single_le_sum (f := fun k : Fin C.K => C.multiplicity k - 1)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have hpos := C.multiplicity_positive j
  omega

theorem unique_double_of_one_extra (hcount : C.cycle.length=C.K+1) :
    ∃ j : Fin C.K, C.multiplicity j=2 ∧
      ∀ k : Fin C.K, k≠j → C.multiplicity k=1 := by
  classical
  have hsum : (∑ j : Fin C.K, (C.multiplicity j-1))=1 := by
    rw [C.excess_sum, hcount]
    omega
  have hexists : ∃ j : Fin C.K, 0 < C.multiplicity j-1 := by
    by_contra hnot
    push Not at hnot
    have hz : (∑ j : Fin C.K, (C.multiplicity j-1))=0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h := hnot j
      omega
    omega
  obtain ⟨j,hj⟩ := hexists
  have hjle : C.multiplicity j-1 ≤ 1 := by
    calc
      _ ≤ ∑ k : Fin C.K, (C.multiplicity k - 1) :=
        Finset.single_le_sum (f := fun k : Fin C.K => C.multiplicity k - 1)
          (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = 1 := hsum
  have hjone : C.multiplicity j-1=1 := by omega
  refine ⟨j, by omega, ?_⟩
  intro k hkj
  have hpair : (C.multiplicity j-1)+(C.multiplicity k-1) ≤
      ∑ l : Fin C.K, (C.multiplicity l-1) := by
    have hsub : ({j,k} : Finset (Fin C.K)) ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun l _ _ => Nat.zero_le (C.multiplicity l-1))
    simpa [hkj.symm] using h
  rw [hsum, hjone] at hpair
  have hkpos := C.multiplicity_positive k
  omega

theorem fiber_eq_singleton_of_multiplicity_one {j : Fin C.K}
    (hj : C.multiplicity j=1) :
    ∃ i : Fin C.cycle.length, C.supportFiber j={i} :=
  Finset.card_eq_one.mp hj

theorem owners_injective_of_equal_count (hcount : C.cycle.length=C.K) :
    Function.Injective (fun i : Fin C.cycle.length => (C.support i).owner) := by
  intro i k hik
  obtain ⟨j,hj⟩ := C.support_owner_used i
  have hi : i ∈ C.supportFiber j := (C.mem_supportFiber i j).mpr hj.symm
  have hk : k ∈ C.supportFiber j :=
    (C.mem_supportFiber k j).mpr (hik.symm.trans hj.symm)
  obtain ⟨l,hl⟩ := C.fiber_eq_singleton_of_multiplicity_one
    (C.multiplicity_one_of_equal_count hcount j)
  rw [hl] at hi hk
  exact (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hk).symm

theorem support_count_le_budget : C.cycle.length ≤ 22-D.B := by
  have hk := C.length_le_interior_sites
  have hm := D.within_budget
  have hBI := D.boundary_add_interior
  change C.cycle.length ≤ D.I at hk
  omega

theorem ordinary_domains (j : Fin C.K) :
    DiskCovering.N22.Lower.Residual.capacityDomain (Residual.ScalarReduction.groupKind (C.multiplicity j))
      (C.arcPartition.usedArc j) := by
  refine ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le, D.arc_le_arcsin_U _, ?_⟩
  intro hmarked
  unfold Residual.ScalarReduction.groupKind at hmarked
  split_ifs at hmarked <;> simp at hmarked

/-- The sole remaining input to the ordinary scalar census is now the
geometric grouped angular-capacity inequality for these same owner arcs.
All count and domain premises have been constructed from the actual cycle.
-/
theorem scalar_census
    (hcycle : 1 ≤ ∑ j : Fin C.K,
      DiskCovering.N22.Lower.Residual.capacity (Residual.ScalarReduction.groupKind (C.multiplicity j))
        (C.arcPartition.usedArc j)) :
    Residual.CountClassification.Survives D.B C.cycle.length C.K :=
  Residual.ScalarReduction.survives_of_groups C.arcPartition C.multiplicity
    C.multiplicity_positive C.multiplicity_sum
    (fun j => D.arc_le_arcsin_U (C.usedOwner j)) hcycle
    D.thirteen_le_boundary D.boundary_le_fifteen C.support_count_le_budget

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
