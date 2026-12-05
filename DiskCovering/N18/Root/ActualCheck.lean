module

public import DiskCovering.N18.Root.PreparedCheck
meta import DiskCovering.N18.Root.PreparedCheck

@[expose] public section

/-! Exact evaluation of the two boxes for the actual KKT certificate. -/

namespace DiskCovering.N18.Root
open scoped BigOperators

private theorem actual_prepared_check : checkPrepared actual = true := by native_decide

/-- The actual two root boxes and multiplier ranges pass the rational check. -/
theorem actual_check : check actual = true :=
  (checkPrepared_eq actual).symm.trans actual_prepared_check

theorem outer_box_check : boxCheck outerRadius = true := by
  have h := actual_check
  simp only [check, Bool.and_eq_true] at h
  exact h.1.1.2

theorem inner_box_check : boxCheck innerRadius = true := by
  have h := actual_check
  simp only [check, Bool.and_eq_true] at h
  exact h.1.2

theorem range_check : rangeCheck = true := by
  have h := actual_check
  simp only [check, Bool.and_eq_true] at h
  exact h.2

theorem radius_range_check :
    0 < x0Q radiusIndex-innerRadius ∧
    x0Q radiusIndex+innerRadius < thresholdU^2 ∧
    x0Q radiusIndex+innerRadius < 1 := by
  have h := range_check
  simp only [rangeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩

theorem multiplier_range_check :
    (∀ i : Fin 72, 0 < x0Q ⟨91+i.val,by omega⟩-innerRadius) ∧
    (∀ i : Fin 11, -(7/625 : ℚ) < x0Q ⟨163+i.val,by omega⟩-innerRadius ∧
      x0Q ⟨163+i.val,by omega⟩+innerRadius < 0) := by
  have h := range_check
  simp only [rangeCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_finRange,true_implies] at h
  exact ⟨h.1.2,h.2⟩

end DiskCovering.N18.Root
