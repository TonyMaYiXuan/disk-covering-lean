module

public import DiskCovering.N22.Lower.Classification.RealVoronoi
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Energy.Graph.ArcResourceTransport
public import DiskCovering.Proof.Obstruction.SixDiskObstruction

@[expose] public section

/-! The rational arc cap is applied to the actual unique owner arcs of an
arbitrary strict competitor.  The finite trigonometric gate and every count
refer to these same arcs. -/

namespace DiskCovering.N22.Lower.Classification
open Root (radius radius_lt_U)
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators

def boundaryArcCap : ℚ := 20375001/250000000
def arcSineLo : ℚ := 253251461769041137/10^18
def arcSineHi : ℚ := 126625730884520569/(5*10^17)

theorem arc_sine_check : Exact.Interval.RationalTrig.checkSinTurn
    (boundaryArcCap/2) arcSineLo arcSineHi = true := by
  decide +kernel

private def upperRadius : ℚ := 253251459836 / 10^12

private theorem radius_lt_upperRadius : radius < (upperRadius : ℝ) := by
  simpa only [show (upperRadius : ℝ) = 253251459836 / 10^12 by norm_num [upperRadius]]
    using radius_lt_U

theorem radius_lt_arc_sine :
    radius < Real.sin (Real.pi * (boundaryArcCap : ℝ)) :=
  radius_lt_upperRadius.trans (Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check
    arc_sine_check (by norm_num [upperRadius, arcSineLo]))

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem arc_lt_cap (k : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) k < (boundaryArcCap : ℝ) :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [boundaryArcCap])
    (D.rho_lt.trans radius_lt_arc_sine) k

/-- The physical arcs also obey the sharper analytic domain endpoint. -/
theorem arc_le_arcsin_U (k : Fin D.B) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) k ≤ Real.arcsin (63312864959/250000000000) / Real.pi := by
  have harc := (Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D) (D.rho_lt.trans radius_lt_upperRadius).le k
  simpa only [show (upperRadius : ℝ) = 63312864959 / 250000000000 by
    norm_num [upperRadius]] using harc

theorem thirteen_le_boundary : 13 ≤ D.B :=
  (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 12)) (by norm_num [boundaryArcCap]) D.arc_lt_cap
    (by norm_num [boundaryArcCap])

noncomputable abbrev I : ℕ := D.interiorSites.card

theorem boundary_add_interior : D.B + D.I = D.m :=
  Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D

/-- Strictness below the fixed rational cap leaves a positive margin at
the boundary of the closed central disk.  No open-to-closed inference or
additional normalization of its actual interior sites is needed. -/
theorem seven_le_interior : 7 ≤ D.I := by
  let U : ℝ := 253251459836/10^12
  let L : ℝ := 1-2*U
  have hρU : D.rho < U := D.rho_lt.trans radius_lt_U
  have hL0 : 0 < L := by norm_num [L, U]
  have hL1 : L ≤ 1 := by norm_num [L, U]
  have hmargin : L+2*D.rho < 1 := by dsimp [L]; linarith
  have hc := Geometry.Rod.TwoLayerBoundaryCount.central_cover D.covering hL0 hL1 hmargin
  have hscaled : D.rho/L ≤ 13/25 := by
    apply (div_le_iff₀ hL0).2
    have hrat : U ≤ 13/25*L := by norm_num [L, U]
    exact hρU.le.trans hrat
  exact Proof.Obstruction.SixDiskObstruction.seven_le_of_cover hc hscaled

theorem boundary_le_fifteen : D.B ≤ 15 := by
  have hI := D.seven_le_interior
  have hsum := D.boundary_add_interior
  have hm := D.within_budget
  omega

theorem boundary_count_range : D.B=13 ∨ D.B=14 ∨ D.B=15 := by
  have hlo := D.thirteen_le_boundary
  have hhi := D.boundary_le_fifteen
  omega

theorem interior_count_range : 7 ≤ D.I ∧ D.I ≤ 9 := by
  have hB := D.thirteen_le_boundary
  have hm := D.within_budget
  have hsum := D.boundary_add_interior
  exact ⟨D.seven_le_interior, by omega⟩

end StrictVoronoiCover
end DiskCovering.N22.Lower.Classification
