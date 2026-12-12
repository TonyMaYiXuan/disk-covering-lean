module

import DiskCovering.N26.Lower.Classification.ResidualBounds
import DiskCovering.N26.Lower.Minimality.TwentyFive
import DiskCovering.N26.Root.Isolation
public import DiskCovering.Proof.StrictCompetitor
public import DiskCovering.N26.Configuration

namespace DiskCovering.N26.Lower
open DiskCovering.Proof (NoStrictCover)

public theorem no_strict_cover : NoStrictCover 26 radius :=
  Classification.no_strict_cover_of_branches Root.radius_le_workingUpper
    Minimality.noStrictCover_twenty_five Classification.shellBounds.toBranchBounds

end DiskCovering.N26.Lower

/-! Unified lower-bound entrypoint for 26 disks. -/
