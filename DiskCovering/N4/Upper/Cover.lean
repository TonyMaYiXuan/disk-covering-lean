module

public import DiskCovering.N4.Configuration
import DiskCovering.Geometry.Basic.Planar

namespace DiskCovering.N4
open Geometry.Basic (unitDisk_iff)

open Root

private theorem quadrant_covered {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hunit : x ^ 2 + y ^ 2 ≤ 1) : (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 ≤ 1 / 2 := by
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1), mul_nonneg hy (sub_nonneg.mpr hy1)]

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 4 centers radius := by
  refine ⟨by unfold radius Root.radius; positivity, ?_⟩
  rintro ⟨x, y⟩ hp
  have hunit : x ^ 2 + y ^ 2 ≤ 1 := (unitDisk_iff (x, y)).1 hp
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact ⟨0, by simpa [sqDist, centers, radius_sq] using quadrant_covered hx hy hunit⟩
  · refine ⟨3, ?_⟩
    have h := quadrant_covered hx (neg_nonneg.mpr hy) (by simpa only [neg_sq] using hunit)
    rw [radius_sq]
    change (x - 1 / 2) ^ 2 + (y - (-1 / 2)) ^ 2 ≤ _
    linarith only [h]
  · refine ⟨1, ?_⟩
    have h := quadrant_covered (neg_nonneg.mpr hx) hy (by simpa only [neg_sq] using hunit)
    rw [radius_sq]
    change (x - (-1 / 2)) ^ 2 + (y - 1 / 2) ^ 2 ≤ _
    linarith only [h]
  · refine ⟨2, ?_⟩
    have h := quadrant_covered (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
      (by simpa only [neg_sq] using hunit)
    rw [radius_sq]
    change (x - (-1 / 2)) ^ 2 + (y - (-1 / 2)) ^ 2 ≤ _
    linarith only [h]

end DiskCovering.N4
