module

public import DiskCovering.N13.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N13.Lower.Classification.Stellar
import DiskCovering.N13.Lower.Residual.Search.CheckedSearch

/-! Unified lower-bound entrypoint for 13 disks. -/
namespace DiskCovering.N13.Lower
open DiskCovering.Proof (NoStrictCover)

/-- No configuration of thirteen disks can cover the unit disk at a strictly smaller radius. -/
public theorem no_strict_cover : NoStrictCover 13 radius := by
  intro c r hc hr
  obtain ⟨b, s, P, hb, ht, base, top, _, hs⟩ :=
    Classification.ActualTarget.actual_target_topology hc hr
  have checked : Residual.Search.GlobalSearch.checkFamily b = true := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact Residual.CheckedSearch.GlobalSearch.family9_checked
    · exact Residual.CheckedSearch.GlobalSearch.family10_checked
    · exact Residual.CheckedSearch.GlobalSearch.family11_checked
    · exact Residual.CheckedSearch.GlobalSearch.family12_checked
  exact Residual.Search.GlobalSearch.family_sound hb checked ht top base P hs

end DiskCovering.N13.Lower
