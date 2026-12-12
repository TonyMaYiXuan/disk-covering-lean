module

public import DiskCovering.N21.Root.Definition

@[expose] public section

namespace DiskCovering.N21.Root

noncomputable def centers : Fin 21 → Point := centersAt exactRoot

theorem center_fourteen : centers 14 = (43 / 100, 0) := slack_center _

theorem center_six_axis : (centers 6).2 = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num

theorem center_seventeen_axis : (centers 17).2 = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num

def reflectionPairs : Fin 9 → Fin 21 × Fin 21 :=
  ![(0, 10), (1, 9), (2, 8), (3, 7), (4, 19), (5, 20),
    (11, 18), (15, 13), (16, 12)]

theorem reflected_centers (k : Fin 9) :
    centers (reflectionPairs k).2 =
      ((centers (reflectionPairs k).1).1, -(centers (reflectionPairs k).1).2) := by
  fin_cases k <;> rfl

end DiskCovering.N21.Root
