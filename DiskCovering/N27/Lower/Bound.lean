module

public import DiskCovering.N27.Root.Radius
public import DiskCovering.N27.Lower.ClassifiedLower
public import DiskCovering.N27.Lower.Classification.CaseCover
public import DiskCovering.N27.Lower.Candidate.LayerComplete
public import DiskCovering.N27.Lower.Residual.PhaseLayerComplete
public import DiskCovering.N27.Lower.Residual.CompletedParents

@[expose] public section

namespace DiskCovering.N27.GlobalLower

theorem no_strict_cover : NoStrictCover 27 radius :=
  ClassifiedLower.no_strict_cover_of_cases
    (Classification.actual_case_cover radius_lt_upperRadius.le)
    (ClassifiedLower.case_exclusion_of_layers Candidate.candidate_layer_complete
      (Residual.phase_layer_complete radius) Residual.other_layer_complete)

end DiskCovering.N27.GlobalLower
