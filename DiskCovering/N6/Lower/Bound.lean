module

public import DiskCovering.N6.Lower.Classification.ShapeTransport
public import DiskCovering.N6.Lower.Path.PathAngle
public import DiskCovering.N6.Lower.Fan.LowerBound

@[expose] public section

namespace DiskCovering.N6.Lower

/-- The original analytic exclusions use the very rod model selected by
the actual classification. -/
theorem no_strict_cover : NoStrictCover 6 radius := by
  apply ShapeTransport.actual_case_cover.no_strict_cover
  intro σ branch model hσ hmodel
  cases branch with
  | fan =>
      obtain ⟨fan, rfl⟩ := hmodel
      exact (not_le_of_gt hσ) (Fan.LowerBound.fan_radius_le fan)
  | path =>
      obtain ⟨path, rfl⟩ := hmodel
      exact (not_lt_of_ge (PathAngle.path_radius_gt path).le)
        (hσ.trans radius_lt_139_250)

end DiskCovering.N6.Lower
