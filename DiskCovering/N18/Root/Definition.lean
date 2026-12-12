module

public import DiskCovering.N18.Root.Soundness
public import DiskCovering.N18.Root.ActualCheck
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The one public radius is the square root of coordinate 90 of the
unique zero of the actual 174-variable system in the certified root box. -/

namespace DiskCovering.N18.Root
noncomputable section

def exactRoot : Box x0 (innerRadius : ℝ) :=
  Classical.choose (exists_unique_zero_in_box inner_box_check)

def vector : Vector := exactRoot.val

theorem in_box : vector ∈ Box x0 (innerRadius : ℝ) := exactRoot.property

theorem F_zero : F vector = 0 :=
  (Classical.choose_spec (exists_unique_zero_in_box inner_box_check)).1

theorem coordinate_bounds (i : Dim) :
    (x0Q i : ℝ)-(innerRadius : ℝ) ≤ vector i ∧
    vector i ≤ (x0Q i : ℝ)+(innerRadius : ℝ) := by
  have h := abs_le.mp (in_box i)
  change -(innerRadius : ℝ) ≤ vector i-(x0Q i : ℝ) ∧
    vector i-(x0Q i : ℝ) ≤ (innerRadius : ℝ) at h
  constructor <;> linarith

theorem in_outer_box : vector ∈ Box x0 (outerRadius : ℝ) := by
  intro i
  exact (in_box i).trans (by norm_num [innerRadius,outerRadius])

theorem unique_in_outer_box {z : Vector}
    (hz : z ∈ Box x0 (outerRadius : ℝ)) (hF : F z = 0) : z = vector := by
  obtain ⟨w,hw,hunique⟩ := exists_unique_zero_in_box outer_box_check
  have hz' := hunique ⟨z,hz⟩ hF
  have hv' := hunique ⟨vector,in_outer_box⟩ F_zero
  exact congrArg Subtype.val (hz'.trans hv'.symm)

theorem squaredRadius_pos : 0 < vector radiusIndex := by
  have h := radius_range_check.1
  have hb := (coordinate_bounds radiusIndex).1
  have hc : (0 : ℝ) < (x0Q radiusIndex : ℝ)-(innerRadius : ℝ) := by exact_mod_cast h
  linarith

theorem squaredRadius_lt_U_sq : vector radiusIndex < (thresholdU : ℝ)^2 := by
  have h : (x0Q radiusIndex : ℝ)+(innerRadius : ℝ) < (thresholdU : ℝ)^2 := by
    exact_mod_cast radius_range_check.2.1
  exact lt_of_le_of_lt (coordinate_bounds radiusIndex).2 h

theorem squaredRadius_lt_one : vector radiusIndex < 1 := by
  have h : (x0Q radiusIndex : ℝ)+(innerRadius : ℝ) < 1 := by
    exact_mod_cast radius_range_check.2.2
  exact lt_of_le_of_lt (coordinate_bounds radiusIndex).2 h

def weight (i : Fin 72) : ℝ := vector ⟨91+i.val,by omega⟩
def multiplier (i : Fin 11) : ℝ := vector ⟨163+i.val,by omega⟩

theorem weight_pos (i : Fin 72) : 0 < weight i := by
  have hc : (0 : ℝ) < (x0Q ⟨91+i.val,by omega⟩ : ℝ)-(innerRadius : ℝ) := by
    exact_mod_cast multiplier_range_check.1 i
  exact lt_of_lt_of_le hc (coordinate_bounds ⟨91+i.val,by omega⟩).1

theorem multiplier_bounds (i : Fin 11) : -(7/625 : ℝ) < multiplier i ∧ multiplier i < 0 := by
  have hlo : -(7/625 : ℝ) < (x0Q ⟨163+i.val,by omega⟩ : ℝ)-(innerRadius : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 (multiplier_range_check.2 i).1
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub] using h
  have hhi : (x0Q ⟨163+i.val,by omega⟩ : ℝ)+(innerRadius : ℝ) < 0 := by
    exact_mod_cast (multiplier_range_check.2 i).2
  exact ⟨lt_of_lt_of_le hlo (coordinate_bounds ⟨163+i.val,by omega⟩).1,
    lt_of_le_of_lt (coordinate_bounds ⟨163+i.val,by omega⟩).2 hhi⟩

end
end DiskCovering.N18.Root

namespace DiskCovering.N18.Root

noncomputable def radius : ℝ := Real.sqrt (Root.vector Root.radiusIndex)

theorem radius_pos : 0 < radius := Real.sqrt_pos.2 Root.squaredRadius_pos

theorem radius_nonneg : 0 ≤ radius := radius_pos.le

theorem radius_sq : radius^2 = Root.vector Root.radiusIndex :=
  Real.sq_sqrt Root.squaredRadius_pos.le

theorem radius_lt_U : radius < (thresholdU : ℝ) := by
  have h := Root.squaredRadius_lt_U_sq
  rw [← radius_sq] at h
  nlinarith [radius_nonneg,thresholdU_pos]

theorem radius_sq_lt_one : radius^2 < 1 := by
  rw [radius_sq]
  exact Root.squaredRadius_lt_one

end DiskCovering.N18.Root
