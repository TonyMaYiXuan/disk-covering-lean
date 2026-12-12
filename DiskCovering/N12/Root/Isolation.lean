module

public import DiskCovering.N12.Root.Radius

@[expose] public section

namespace DiskCovering.N12.Root
open Exact.Interval.IntervalHorner

/-- Existence and uniqueness of the optimal covering radius in the certified interval. -/
public theorem root_exists_unique :
    ∃! r : ℝ, 0 < r ∧ r < (4 : ℝ) / 11 ∧ eval radiusCoeffs r = 0 :=
  radius_root_exists_unique

end DiskCovering.N12.Root
