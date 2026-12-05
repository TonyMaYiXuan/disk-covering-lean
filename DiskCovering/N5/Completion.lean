module

public import DiskCovering.N5.Upper.Cover
import DiskCovering.N5.Lower.Bound

namespace DiskCovering.N5

/-- The minimum radius for covering the unit disk by five congruent disks. -/
public theorem optimalRadius_5 : optimalRadius 5 = radius :=
  optimalRadius_eq_of_feasible_of_lower_bound ⟨centers, covers_optimal⟩
    (fun _ => radius_le_of_feasible)

end DiskCovering.N5
