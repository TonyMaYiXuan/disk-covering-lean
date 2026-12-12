module

public import DiskCovering.N1.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.Geometry.Basic.Plane

namespace DiskCovering.N1.Lower
open DiskCovering.Proof (NoStrictCover)

/-- The two antipodal unit points have average squared distance at least one
from any common center. -/
public theorem no_strict_cover : NoStrictCover 1 radius := by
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

end DiskCovering.N1.Lower
