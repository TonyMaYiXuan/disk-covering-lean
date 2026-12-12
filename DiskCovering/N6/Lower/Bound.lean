module

public import DiskCovering.N6.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N6.Lower.Classification.ShapeTransport
import DiskCovering.N6.Lower.Classification.Path.PathAngle
import DiskCovering.N6.Lower.Classification.Fan.LowerBound

namespace DiskCovering.N6.Lower
open Classification.Path (radius_lt_139_250)
open Root (radius)
open DiskCovering.Proof (NoStrictCover)

/-- The original analytic exclusions use the very rod model selected by
the actual classification. -/
public theorem no_strict_cover : NoStrictCover 6 radius := by
  apply Classification.ShapeTransport.actual_case_cover.no_strict_cover
  intro σ branch model hσ hmodel
  cases branch with
  | fan =>
      obtain ⟨fan, rfl⟩ := hmodel
      exact (not_le_of_gt hσ) (Classification.Fan.LowerBound.fan_radius_le fan)
  | path =>
      obtain ⟨path, rfl⟩ := hmodel
      exact (not_lt_of_ge (Classification.Path.PathAngle.path_radius_gt path).le)
        (hσ.trans radius_lt_139_250)

end DiskCovering.N6.Lower
