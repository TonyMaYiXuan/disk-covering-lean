module

import DiskCovering.N27.Root.Radius
import DiskCovering.N27.Lower.Classification.ClassifiedLower
import DiskCovering.N27.Lower.Classification.Bundle06
import DiskCovering.N27.Lower.Candidate.LayerComplete
import DiskCovering.N27.Lower.Residual.PhaseLayerComplete
import DiskCovering.N27.Lower.Residual.CompletedParents
public import DiskCovering.Proof.StrictCompetitor
public import DiskCovering.N27.Configuration

namespace DiskCovering.N27.Lower
open Root (radius_lt_upperRadius)
open DiskCovering.Proof (NoStrictCover)

public theorem no_strict_cover : NoStrictCover 27 radius :=
  Classification.ClassifiedLower.no_strict_cover_of_cases
    (Classification.actual_case_cover radius_lt_upperRadius.le)
    (Classification.ClassifiedLower.case_exclusion_of_layers Candidate.candidate_layer_complete
      (Residual.phase_layer_complete Root.radius) Residual.other_layer_complete)

end DiskCovering.N27.Lower

/-! Unified lower-bound entrypoint for 27 disks. -/
