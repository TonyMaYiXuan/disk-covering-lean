module

public import DiskCovering.N13.Configuration
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Existence
meta import DiskCovering.N13.Root.Isolation
meta import DiskCovering.N13.Configuration

@[expose] public section

namespace DiskCovering.N13

private theorem interval_square :
    ((34664545692738964346786973819387878953718745 : ℚ) / 10^44)^2 ≤ Root.midpointQ 62 - Root.boxWidth ∧
    Root.midpointQ 62 + Root.boxWidth ≤ ((34664545692738964346786973819387878953718746 : ℚ) / 10^44)^2 := by native_decide

private theorem square_bounds :
    (0.34664545692738964346786973819387878953718745 : ℝ)^2 ≤ Root.exactRoot 62 ∧
    Root.exactRoot 62 ≤ (0.34664545692738964346786973819387878953718746 : ℝ)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (Root.exactRoot_mem 62)
  have hlo := (Rat.cast_le (K := ℝ)).2 interval_square.1
  have hhi := (Rat.cast_le (K := ℝ)).2 interval_square.2
  simp only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add] at hlo hhi
  constructor <;> linarith

theorem radius_bounds :
    0.34664545692738964346 ≤ radius ∧
      radius ≤ 0.34664545692738964347 := by
  have hl := Real.sqrt_le_sqrt square_bounds.1
  have hu := Real.sqrt_le_sqrt square_bounds.2
  rw [Real.sqrt_sq (by norm_num)] at hl hu
  exact ⟨le_trans (by norm_num) hl, le_trans hu (by norm_num)⟩

/-- Positivity of the optimal covering radius. -/
public theorem radius_pos : 0 < radius :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.34664545692738964346) radius_bounds.1

theorem radius_sq : radius ^ 2 = Root.exactRoot 62 :=
  Real.sq_sqrt ((sq_nonneg _).trans square_bounds.1)

end DiskCovering.N13
