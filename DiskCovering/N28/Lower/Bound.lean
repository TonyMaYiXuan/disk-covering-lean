module

import DiskCovering.N28.Lower.Minimality.TwoDeepReduction
import DiskCovering.N28.Lower.B15.CaseCover
import DiskCovering.N28.Lower.B16.Reduction
import DiskCovering.N28.Lower.B17.Reduction
import DiskCovering.N28.Lower.B18.OriginalExclusion
public import DiskCovering.Proof.StrictCompetitor
public import DiskCovering.N28.Configuration

namespace DiskCovering.N28.Lower
open DiskCovering.Proof (NoStrictCover)

public theorem no_strict_cover : NoStrictCover 28 radius :=
  Classification.CaseCover.no_strict_cover_of_cases Minimality.no_strict_cover_27
    B15.owner_exclusion B16.bounds B17.seventeen_owners B18.eighteen_owners

end DiskCovering.N28.Lower

/-! Unified lower-bound entrypoint for 28 disks. -/
