module

public import DiskCovering.N3.Configuration
import DiskCovering.Geometry.Basic.Planar

namespace DiskCovering.N3
open Geometry.Basic (unitDisk_iff)

open Root

-- The disk on the horizontal axis covers its 120-degree sector.
private theorem sector_covered {x y : ℝ} (hunit : x ^ 2 + y ^ 2 ≤ 1)
    (hlo : -(Real.sqrt 3 * x) ≤ y) (hhi : y ≤ Real.sqrt 3 * x) :
    (x - 1 / 2) ^ 2 + y ^ 2 ≤ 3 / 4 := by
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < Real.sqrt 3)
  have hcone : y ^ 2 ≤ 3 * x ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ Real.sqrt 3 * x + y by linarith)
    nlinarith only [h, congrArg (fun z : ℝ => z * x ^ 2) sqrt_three_sq]
  by_cases hhalf : x ≤ 1 / 2
  · have h := mul_nonneg hx (show 0 ≤ 1 / 2 - x by linarith)
    nlinarith only [hcone, h, hhalf]
  · linarith [show 1 / 2 < x from lt_of_not_ge hhalf]

private theorem upper_sector_covered {x y : ℝ} (hunit : x ^ 2 + y ^ 2 ≤ 1)
    (hy : 0 ≤ y) (hyx : Real.sqrt 3 * x ≤ y) :
    (x + 1 / 4) ^ 2 + (y - Real.sqrt 3 / 4) ^ 2 ≤ 3 / 4 := by
  -- Rotation by -120 degrees takes this sector to the horizontal one.
  let X := (-x + Real.sqrt 3 * y) / 2
  let Y := (-Real.sqrt 3 * x - y) / 2
  have hnorm : X ^ 2 + Y ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [X, Y]
    linear_combination ((x ^ 2 + y ^ 2) / 4) * sqrt_three_sq
  have hlo : -(Real.sqrt 3 * X) ≤ Y := by
    dsimp [X, Y]
    nlinarith only [hyx, congrArg (fun z : ℝ => z * y) sqrt_three_sq]
  have hhi : Y ≤ Real.sqrt 3 * X := by
    dsimp [X, Y]
    nlinarith only [hy, congrArg (fun z : ℝ => z * y) sqrt_three_sq]
  have hdist : (x + 1 / 4) ^ 2 + (y - Real.sqrt 3 / 4) ^ 2 = (X - 1 / 2) ^ 2 + Y ^ 2 := by
    dsimp [X, Y]
    linear_combination (1 / 16 - (x ^ 2 + y ^ 2) / 4) * sqrt_three_sq
  rw [hdist]
  exact sector_covered (hnorm.le.trans hunit) hlo hhi

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 3 centers radius := by
  refine ⟨by unfold radius Root.radius; positivity, ?_⟩
  rintro ⟨x, y⟩ hp
  have hunit : x ^ 2 + y ^ 2 ≤ 1 := (unitDisk_iff (x, y)).1 hp
  by_cases hright : |y| ≤ Real.sqrt 3 * x
  · obtain ⟨hlo, hhi⟩ := abs_le.mp hright
    exact ⟨0, by simpa [sqDist, centers, radius_sq] using sector_covered hunit hlo hhi⟩
  · by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy] at hright
      refine ⟨1, ?_⟩
      rw [radius_sq]
      change (x - (-1 / 4)) ^ 2 + (y - Real.sqrt 3 / 4) ^ 2 ≤ _
      linarith only [upper_sector_covered hunit hy (lt_of_not_ge hright).le]
    · rw [abs_of_neg (lt_of_not_ge hy)] at hright
      have hunit' : x ^ 2 + (-y) ^ 2 ≤ 1 := by simpa only [neg_sq] using hunit
      have h := upper_sector_covered hunit' (neg_nonneg.mpr (le_of_not_ge hy))
        (lt_of_not_ge hright).le
      refine ⟨2, ?_⟩
      simp only [radius_sq]
      change (x - (-1 / 4)) ^ 2 + (y - (-Real.sqrt 3 / 4)) ^ 2 ≤ _
      linarith only [h]

end DiskCovering.N3
