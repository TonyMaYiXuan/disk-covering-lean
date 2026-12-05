module

public import DiskCovering.N23.Configuration
import all DiskCovering.N23.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N23.Upper.Cover
import DiskCovering.N23.Lower.Bound

namespace DiskCovering.N23

private theorem coversExact : covers 23 centers radius := Upper.covers_exactRoot

/-- The stated centers cover the closed unit disk at the optimal radius. -/
public theorem covers_optimal : covers 23 centers radius := coversExact

private theorem noStrictCover : NoStrictCover 23 radius := by
  intro c r hc hr
  obtain ⟨D, _, hρ⟩ := Classification.reduce_strict_cover hc hr radius_lt_U.le
  rcases D.remaining_of_strict hρ with ⟨hB, _, hs, hd, hq⟩ | ⟨hB, _, _, _, hc, _⟩
  · exact R1.b14_single_deep_excludes D hB hs hd hq
  · exact R2.b15_outer_caps_excludes D hB hc

/-- The optimal radius for covering the closed unit disk by 23 congruent disks. -/
public theorem optimalRadius_23 : optimalRadius 23 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal noStrictCover

end DiskCovering.N23
