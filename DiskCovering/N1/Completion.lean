module

public import DiskCovering.N1.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.N1.Completion

theorem actual_cover : covers 1 centers radius := by
  refine ⟨by norm_num [radius], fun p hp => ⟨0, ?_⟩⟩
  simpa [radius, centers, inUnitDisk] using hp

/-- The two antipodal unit points have average squared distance at least one
from any common center. -/
private theorem no_strict_cover : NoStrictCover 1 radius := by
  intro c r hc hr
  obtain ⟨i, hi⟩ := hc.2 (1, 0) (by norm_num [inUnitDisk, sqDist])
  obtain ⟨j, hj⟩ := hc.2 (-1, 0) (by norm_num [inUnitDisk, sqDist])
  rw [Fin.eq_zero i] at hi
  rw [Fin.eq_zero j] at hj
  have hr' : r < 1 := hr
  have hrs : r ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ hc.1 (by norm_num : (0 : ℝ) ≤ 1)).2 hr'
  dsimp [sqDist] at hi hj
  nlinarith [sq_nonneg (c 0).1, sq_nonneg (c 0).2]

theorem optimality : optimalRadius 1 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover actual_cover no_strict_cover

end DiskCovering.N1.Completion

namespace DiskCovering.N1

/-- The stated center covers the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 1 centers radius :=
  Completion.actual_cover

/-- The minimum radius for covering the unit disk by one disk. -/
public theorem optimalRadius_1 : optimalRadius 1 = radius :=
  Completion.optimality

end DiskCovering.N1
