module

public import DiskCovering.N18.Lower.Classification.ActualFanCoreDegree
public import DiskCovering.N18.Lower.Classification.CapFanGuardCount

@[expose] public section

/-!
The guard ledger is attached to the exact BII faces at the ends of the
actual fan paths.  A reflected inner labeling changes only the indexing
of those same faces.  Adjacent fan owner words glue at exactly the same
physical guard, including the cyclic seam and every empty fan.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

def supportGuard (i : Fin L.branch.k) : Fin P.boundary.count :=
  (L.circleSupportDatum P i).guard

theorem supportGuard_forward (h : L.circle.next=finRotate L.branch.k)
    (i : Fin L.branch.k) : L.supportGuard P i=L.circle.guard i := by
  simp [supportGuard,circleSupportDatum,h]

theorem supportGuard_backward (h : L.circle.next≠finRotate L.branch.k)
    (i : Fin L.branch.k) : L.supportGuard P i=L.circle.guard (finRotate L.branch.k i) := by
  simp [supportGuard,circleSupportDatum,h]

theorem supportGuardSet_eq :
    Finset.univ.image (L.supportGuard P)=L.circle.guardSet := by
  by_cases h : L.circle.next=finRotate L.branch.k
  · have heq : L.supportGuard P = L.circle.guard :=
      funext (L.supportGuard_forward P h)
    simp only [heq,DiskCovering.N18.Lower.Classification.SupportedCircle.guardSet]
  · ext b
    constructor
    · intro hb
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
      rw [L.supportGuard_backward P h i] at hi
      exact Finset.mem_image.mpr ⟨finRotate L.branch.k i,Finset.mem_univ _,hi⟩
    · intro hb
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨(finRotate L.branch.k).symm i,Finset.mem_univ _,?_⟩
      rw [L.supportGuard_backward P h,(finRotate L.branch.k).apply_symm_apply]
      exact hi

theorem supportGuard_minimum : DiskCovering.N18.Lower.Classification.Census.minimumGuards L.branch≤
    (Finset.univ.image (L.supportGuard P)).card := by
  rw [L.supportGuardSet_eq P]
  have h := L.circle.distinct_guard_bounds L.circle_ray
  unfold DiskCovering.N18.Lower.Classification.Census.minimumGuards
  split_ifs with hB
  · exact h.2 (L.boundary_count.trans hB)
  · exact h.1

theorem positive_guard_injective (hpositive : DiskCovering.N18.Lower.Classification.Census.positiveBranch L.branch=true) :
    Function.Injective (L.supportGuard P) := by
  have hcases : (L.branch.B=11 ∧ L.branch.k=6) ∨
      (L.branch.B=12 ∧ L.branch.k=5) ∨ (L.branch.B=13 ∧ L.branch.k=5) := by
    have h := L.branch_mem
    simp only [DiskCovering.N18.Lower.Classification.Census.branches,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h <;> rw [h] at hpositive ⊢ <;>
      norm_num [DiskCovering.N18.Lower.Classification.Census.positiveBranch] at *
  have hlower := L.circle.distinct_guard_bounds L.circle_ray
  have hupper := L.circle.guardSet_card_le
  have hcard : L.circle.guardSet.card=L.branch.k := by
    rcases hcases with ⟨hB,hk⟩ | ⟨hB,hk⟩ | ⟨hB,hk⟩
    · have hsix := hlower.2 (L.boundary_count.trans hB)
      omega
    · omega
    · omega
  have hinj := L.circle.guard_injective_of_card hcard
  intro i j hij
  by_cases h : L.circle.next=finRotate L.branch.k
  · rw [L.supportGuard_forward P h i,L.supportGuard_forward P h j] at hij
    exact hinj hij
  · rw [L.supportGuard_backward P h i,L.supportGuard_backward P h j] at hij
    exact (finRotate L.branch.k).injective (hinj hij)

theorem positive_fan_nonempty (hpositive : DiskCovering.N18.Lower.Classification.Census.positiveBranch L.branch=true)
    (i : Fin L.branch.k) : (actualMixedFan P L i).bbi P≠[] := by
  intro hempty
  have hguards := ((actualMixedFan P L i).empty_iff_equal_guards P).1 hempty
  have hi : (finRotate L.branch.k).symm i=i := L.positive_guard_injective P hpositive hguards
  have hh := congrArg (finRotate L.branch.k) hi
  exact L.circle_forward_ne P i (by
    simpa only [(finRotate L.branch.k).apply_symm_apply] using hh.symm)

/-- Exact cyclic gluing of the actual owner words.  No nonempty-fan
assumption occurs: a zero run contributes its single unchanged owner. -/
theorem ownerPaths_glue (i : Fin L.branch.k) :
    (actualMixedFan P L i).ownerPath P
      (Fin.last ((actualMixedFan P L i).bbi P).length) =
    (actualMixedFan P L (finRotate L.branch.k i)).ownerPath P ⟨0,by omega⟩ := by
  rw [DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerPath_last,DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerPath_first]
  exact congrArg (fun j => (L.circleSupportDatum P j).guard)
    ((finRotate L.branch.k).symm_apply_apply i).symm

theorem incomingGuardSet_eq :
    (Finset.univ.image (fun i : Fin L.branch.k =>
      (actualMixedFan P L i).ownerPath P ⟨0,by omega⟩))=L.circle.guardSet := by
  rw [← L.supportGuardSet_eq P]
  ext b
  constructor
  · intro hb
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
    rw [DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerPath_first] at hi
    exact Finset.mem_image.mpr ⟨(finRotate L.branch.k).symm i,Finset.mem_univ _,hi⟩
  · intro hb
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨finRotate L.branch.k i,Finset.mem_univ _,?_⟩
    rw [DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerPath_first,(finRotate L.branch.k).symm_apply_apply]
    exact hi

theorem incoming_guard_minimum : DiskCovering.N18.Lower.Classification.Census.minimumGuards L.branch≤
    (Finset.univ.image (fun i : Fin L.branch.k =>
      (actualMixedFan P L i).ownerPath P ⟨0,by omega⟩)).card := by
  rw [L.incomingGuardSet_eq P,← L.supportGuardSet_eq P]
  exact L.supportGuard_minimum P

end RawInnerLabeling

end
end DiskCovering.N18.Lower.Classification.ActualDisk
