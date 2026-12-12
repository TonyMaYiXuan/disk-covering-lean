module

public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.N22.Root.Radius

@[expose] public section

namespace DiskCovering.N22.Lower.Classification
open Root (radius radius_lt_U)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

abbrev StrictVoronoiCover := RadialStrictVoronoiCover 22 radius

theorem reduce_strict_cover {c : Fin 22 → Point} {r : ℝ}
    (hc : covers 22 c r) (hr : r < radius) :
    ∃ D : StrictVoronoiCover, r < D.rho :=
  reduce_strict_radial_voronoi_cover hc hr (by linarith [radius_lt_U])

noncomputable section

end
end DiskCovering.N22.Lower.Classification
