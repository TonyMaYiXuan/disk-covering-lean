module

public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover

@[expose] public section

namespace DiskCovering.N21.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

abbrev StrictVoronoiCover (R : ℝ) := RadialStrictVoronoiCover 21 R

theorem reduce_strict_cover {c : Fin 21 → Point} {r R : ℝ}
    (hc : covers 21 c r) (hr : r < R) (hR : R < 1 / 2) :
    ∃ D : StrictVoronoiCover R, r < D.rho :=
  reduce_strict_radial_voronoi_cover hc hr hR

noncomputable section

end
end DiskCovering.N21.Lower.Classification
