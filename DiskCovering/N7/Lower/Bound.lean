module

public import DiskCovering.N7.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.Geometry.Radial.RadialArcCapacity

namespace DiskCovering.N7.Lower
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

open Geometry.UnitDiskVoronoi
open Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity

/-- A strictly smaller covering would require more than six boundary cells,
while one of the seven Voronoi cells must miss the boundary. -/
private theorem not_covers_of_lt {c : Fin 7 → Point} {r : ℝ}
    (hc : covers 7 c r) (hr : r < radius) : False := by
  obtain ⟨σ, moved, _, hσ, hnorm⟩ :=
    strict_cover_has_radial_general_position hc hr (by norm_num [radius, Root.radius])
  have hσhalf : σ < 1 / 2 := by simpa [radius, Root.radius] using hσ
  obtain ⟨cycle⟩ := boundaryCycle_exists hnorm hσhalf
  have ha : Real.arcsin σ < Real.pi / 6 := by
    have hs := Real.arcsin_lt_arcsin (by linarith [hnorm.covering.1] : -1 ≤ σ)
      hσhalf (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])] at hs
  have hlo := boundary_count_gt cycle hnorm hσhalf 6 (by norm_num; linarith)
  have hhi := boundary_count_lt_center_count cycle hnorm hσhalf
  omega

public theorem no_strict_cover : NoStrictCover 7 radius :=
  fun _ _ hc hr => not_covers_of_lt hc hr

end DiskCovering.N7.Lower
