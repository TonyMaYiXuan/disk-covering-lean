module

public import DiskCovering.N14.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N14.Lower.Classification.Complete
import DiskCovering.N14.Lower.Classification.ExcludedModels

/-! Global exclusion for the original fourteen-disk covering predicate.
The strictly enlarged competing radius is chosen before any finite model;
all actual sites, owners, witnesses and rods are then supplied by the
geometric classification of that same prepared cover. -/
namespace DiskCovering.N14.Lower
open DiskCovering.Proof (NoStrictCover)

/-- No configuration of fourteen disks can cover the unit disk at a strictly smaller radius. -/
public theorem no_strict_cover : NoStrictCover 14 radius := by
  intro c r hc hr
  obtain ⟨ρ, _hrρ, hρ, D, _hB, _hI, _hI4, _harcs, _hsum⟩ :=
    Classification.strict_cover_has_actual_boundary_data hc hr
      (Classification.radius_lt_majorant Root.rootGoal).le
  have hU : ρ < Classification.radiusMajorant :=
    hρ.trans (Classification.radius_lt_majorant Root.rootGoal)
  exact Classification.ten_models_impossible hρ
    (Classification.classified D hU)

end DiskCovering.N14.Lower
