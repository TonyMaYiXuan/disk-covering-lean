module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover

@[expose] public section

namespace DiskCovering.N23.Lower.Classification
open Root (U U_lt_half U_lt_quarter U_lt_third)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

/-- The cardinality remains the actual number of irredundant sites, at most 23.
It is never padded back to 23.  The original private witnesses, all actual
Voronoi faces, and the actual owner cycle are retained by the common type. -/
abbrev StrictVoronoiCover := RadialStrictVoronoiCover 23 U

/-- Prepare below the requested strict target before weakening its ceiling
to U.  Thus the fresh radius cannot escape above the exact candidate radius. -/
theorem reduce_strict_cover {c : Fin 23 → Point} {r target : ℝ}
    (hc : covers 23 c r) (hr : r < target) (htarget : target ≤ U) :
    ∃ D : StrictVoronoiCover, r < D.rho ∧ D.rho < target := by
  obtain ⟨D, hrD⟩ := reduce_strict_radial_voronoi_cover hc hr
    (htarget.trans_lt U_lt_half)
  let E : StrictVoronoiCover := {
    rho := D.rho
    rho_lt := D.rho_lt.trans_le htarget
    rho_half := D.rho_half
    prepared := D.prepared
  }
  exact ⟨E, hrD, D.rho_lt⟩

namespace StrictVoronoiCover

theorem rho_quarter (D : StrictVoronoiCover) : D.rho < 1 / 4 :=
  D.rho_lt.trans U_lt_quarter

theorem rho_third (D : StrictVoronoiCover) : D.rho < 1 / 3 :=
  D.rho_lt.trans U_lt_third

end StrictVoronoiCover
end DiskCovering.N23.Lower.Classification
