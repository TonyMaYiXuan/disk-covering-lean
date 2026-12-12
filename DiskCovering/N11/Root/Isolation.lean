module

public import DiskCovering.N11.Root.ExactRoot

@[expose] public section

namespace DiskCovering.N11.Root
open Exact.Interval.IntervalHorner

/-- Existence and uniqueness of the optimal covering radius in the certified interval. -/
public theorem root_exists_unique :
    ∃! r : ℝ, r ∈ Set.Icc lower upper ∧ eval radiusCoeffs r = 0 :=
  radius_root_exists_unique

end DiskCovering.N11.Root
