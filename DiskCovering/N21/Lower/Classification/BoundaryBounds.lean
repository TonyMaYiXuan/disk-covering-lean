module

public import DiskCovering.N21.Lower.Classification.RealVoronoi
public import DiskCovering.Energy.Graph.ArcResourceTransport
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Geometry.Radial.RadialArcCapacity
public import DiskCovering.N21.Lower.Classification.SixCircleCapacity

@[expose] public section

/-! The rational arc cap is applied to the actual unique owner arcs of an
arbitrary strict competitor.  The finite trigonometric gate and every count
refer to these same arcs. -/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators

def boundaryArcCap : ℚ := 84661117/1000000000
def arcSineLo : ℚ := 262846001592384017/10^18
def arcSineHi : ℚ := 131423000796192009/(5*10^17)

theorem arc_sine_check : Exact.Interval.RationalTrig.checkSinTurn
    (boundaryArcCap/2) arcSineLo arcSineHi = true := by
  decide +kernel

/-- The fixed comparison cap used throughout the N21 exclusion data. -/
def upperRadius : ℚ := 131423 / 500000

theorem upperRadius_lt_half : (upperRadius : ℝ) < 1 / 2 := by
  norm_num [upperRadius]

theorem upperRadius_lt_arc_sine :
    (upperRadius : ℝ) < Real.sin (Real.pi * (boundaryArcCap : ℝ)) :=
  Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check arc_sine_check
    (by norm_num [upperRadius, arcSineLo])

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem arc_lt_cap (k : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) k < (boundaryArcCap : ℝ) :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [boundaryArcCap])
    ((D.rho_lt.trans_le hR).trans upperRadius_lt_arc_sine) k

include hR in
/-- The physical arcs also obey the sharper analytic domain endpoint. -/
theorem arc_le_arcsin_U (k : Fin D.B) :
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) k ≤ Real.arcsin ((upperRadius : ℝ)) / Real.pi :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D) (D.rho_lt.le.trans hR) k

include hR in
theorem twelve_le_boundary : 12 ≤ D.B :=
  (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 11)) (by norm_num [boundaryArcCap]) (D.arc_lt_cap hR)
    (by norm_num [boundaryArcCap])

noncomputable abbrev I : ℕ := D.interiorSites.card

theorem boundary_add_interior : D.B + D.I = D.m :=
  Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D

/-- A fixed closed central disk is covered by the actual interior labels.
The restriction and rescaling are the proved shared construction, so this is
not an existential set of unrelated replacement centers. -/
def centralRadius : ℚ := 1 - 2 * upperRadius

theorem centralRadius_pos : (0 : ℝ) < (centralRadius : ℝ) := by
  norm_num [centralRadius, upperRadius]

theorem centralRadius_le_one : (centralRadius : ℝ) ≤ (1 : ℝ) := by
  norm_num [centralRadius, upperRadius]

include hR in
theorem actual_central_cover :
    covers D.I
      (Geometry.Rod.TwoLayerBoundaryCount.centralCenters D.center (centralRadius : ℝ))
      (D.rho / (centralRadius : ℝ)) := by
  have hsmall : D.rho < (upperRadius : ℝ) := D.rho_lt.trans_le hR
  have hmargin : (centralRadius : ℝ) + 2 * D.rho < 1 := by
    norm_num [centralRadius, Rat.cast_sub, Rat.cast_mul, Rat.cast_one] at ⊢
    linarith
  exact Geometry.Rod.TwoLayerBoundaryCount.central_cover D.covering
    centralRadius_pos centralRadius_le_one hmargin

include hR in
theorem central_scaled_radius_lt_five_ninths :
    D.rho / (centralRadius : ℝ) < 5 / 9 := by
  apply (div_lt_iff₀ centralRadius_pos).2
  have hsmall : D.rho < (upperRadius : ℝ) := D.rho_lt.trans_le hR
  have hrat : (upperRadius : ℝ) < (5 : ℝ) / 9 * (centralRadius : ℝ) := by
    norm_num [upperRadius, centralRadius]
  exact hsmall.trans hrat

include hR in
/-- The independently proved 41-point obstruction excludes five or fewer
actual interior disks at the central scaled radius. -/
theorem six_le_interior : 6 ≤ D.I :=
  DiskCovering.N21.Lower.Classification.SixCircleCapacity.six_le_of_cover (D.actual_central_cover hR)
    (D.central_scaled_radius_lt_five_ninths hR).le

include hR in
theorem boundary_le_fifteen : D.B ≤ 15 := by
  have hi := D.six_le_interior hR
  have hsum := D.boundary_add_interior
  have hm := D.within_budget
  omega

include hR in
theorem not_boundary_ge_sixteen (hB : 16 ≤ D.B) : False := by
  have hmax := D.boundary_le_fifteen hR
  omega

include hR in
/-- The only high-boundary case surviving these elementary obstructions uses
all 21 actual sites, with exactly six actual interior labels. -/
theorem fifteen_forces_exact_counts (hB : D.B = 15) :
    D.m = 21 ∧ D.I = 6 := by
  have hi := D.six_le_interior hR
  have hsum := D.boundary_add_interior
  have hm := D.within_budget
  omega

include hR in
/-- The high-boundary branch gives an actual unit-disk cover by at most six
interior labels at radius strictly below 5/9.  Closing that branch requires the
six-disk 5/9 obstruction; the weaker shared 13/25 theorem does not suffice. -/
theorem high_boundary_actual_six_cover (hB : 15 ≤ D.B) :
    D.I ≤ 6 ∧
      covers D.I
        (Geometry.Rod.TwoLayerBoundaryCount.centralCenters D.center (centralRadius : ℝ))
        (D.rho / (centralRadius : ℝ)) ∧
      D.rho / (centralRadius : ℝ) < 5 / 9 := by
  have hsum := D.boundary_add_interior
  have hm := D.within_budget
  exact ⟨by omega, D.actual_central_cover hR,
    D.central_scaled_radius_lt_five_ninths hR⟩

include hR in
/-- The lower boundary-count branch is closed for the actual diagram of every
strict competitor. -/
theorem not_boundary_le_eleven (hB : D.B ≤ 11) : False := by
  have hlow := D.twelve_le_boundary hR
  omega

end StrictVoronoiCover
end DiskCovering.N21.Lower.Classification
