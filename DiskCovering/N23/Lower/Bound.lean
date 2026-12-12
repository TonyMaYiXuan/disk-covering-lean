module

public import DiskCovering.N23.Configuration
import DiskCovering.N23.Lower.Classification.RemainingCases
import DiskCovering.N23.Lower.Residual.R1.Complete
import DiskCovering.N23.Lower.Residual.R2.Complete
public import DiskCovering.Proof.StrictCompetitor

/-! Unified lower-bound entrypoint for 23 disks. -/
namespace DiskCovering.N23.Lower
open DiskCovering.N23.Root (radius_lt_U)

/-- No strict competitor exists below the canonical radius for 23 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 23 radius := by
  intro c r hc hr
  obtain ⟨D, _, hρ⟩ := Classification.reduce_strict_cover hc hr radius_lt_U.le
  rcases D.remaining_of_strict hρ with ⟨hB, _, hs, hd, hq⟩ | ⟨hB, _, _, _, hc, _⟩
  · exact Residual.R1.b14_single_deep_excludes D hB hs hd hq
  · exact Residual.R2.b15_outer_caps_excludes D hB hc

end DiskCovering.N23.Lower
