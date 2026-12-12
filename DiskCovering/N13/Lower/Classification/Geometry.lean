module

public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.N13.Root.RadiusBounds
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualLinks

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.Reduction
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle vsub)

open scoped BigOperators
open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi

abbrev limitQ : ℚ := 346645456927389644 / 10^18
abbrev gapCapQ : ℚ := 1127 / 10000
abbrev chordCapQ : ℚ := 2440 / 10000

set_option maxRecDepth 4096 in
theorem owner_sine : (limitQ : ℝ) < Real.sin (Real.pi * (gapCapQ : ℝ)) :=
  Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check
    (upper := limitQ) (cap := gapCapQ) (lo := 34665 / 100000) (hi := 1)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem chord_sine : ((2 * limitQ : ℚ) : ℝ) < (Real.sin (Real.pi * (chordCapQ : ℝ)) : ℝ) :=
  Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check
    (upper := 2 * limitQ) (cap := chordCapQ) (lo := 6933 / 10000) (hi := 1)
    (by decide +kernel) (by decide +kernel)

theorem actual_arc_cap {R : ℝ} (D : RadialStrictVoronoiCover 13 R) (hR : R ≤ (limitQ : ℝ))
    (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (gapCapQ : ℝ) :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [gapCapQ])
    (D.rho_lt.trans ((lt_of_le_of_lt hR owner_sine))) i

/-- Every strict competitor supplies a genuine irredundant diagram in one of the four families. -/
theorem families_of_cover {c : Fin 13 → Point} {r R : ℝ} (hc : covers 13 c r)
    (hr : r < R) (hR : R ≤ (limitQ : ℝ)) :
    ∃ D : RadialStrictVoronoiCover 13 R, r < D.rho ∧
      (D.B = 9 ∨ D.B = 10 ∨ D.B = 11 ∨ D.B = 12) ∧
      (∀ i : Fin D.B, (Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (gapCapQ : ℝ)) := by
  have hhalf : R < 1 / 2 := hR.trans_lt (by norm_num [limitQ])
  obtain ⟨D, hD⟩ := reduce_strict_radial_voronoi_cover hc hr hhalf
  have hcap := actual_arc_cap D hR
  have hlo := (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 8)) (by norm_num [gapCapQ]) hcap
    (by norm_num [gapCapQ])
  have hhi := D.boundary_count_lt_budget
  exact ⟨D, hD, by omega, hcap⟩

/-- A center face keeps its physical witness in all three stellar subfaces.
The new site is placed at the first center of the old face. -/
theorem stellar_rods {a b c p : Point} {r : ℝ}
    (ha : sqDist p a ≤ r^2) (hb : sqDist p b ≤ r^2) (hc : sqDist p c ≤ r^2) :
    ∃ v : Point, (sqDist p a ≤ r^2 ∧ sqDist p b ≤ r^2 ∧ sqDist p v ≤ r^2) ∧
      (sqDist p b ≤ r^2 ∧ sqDist p c ≤ r^2 ∧ sqDist p v ≤ r^2) ∧
      (sqDist p c ≤ r^2 ∧ sqDist p a ≤ r^2 ∧ sqDist p v ≤ r^2) :=
  ⟨a, ⟨ha,hb,ha⟩, ⟨hb,hc,ha⟩, ⟨hc,ha,ha⟩⟩

theorem radius_le_limit : radius ≤ (limitQ : ℝ) :=
  radius_bounds.2.trans (by norm_num [limitQ])

theorem actual_families {c : Fin 13 → Point} {r : ℝ} (hc : covers 13 c r) (hr : r < radius) :
    ∃ D : RadialStrictVoronoiCover 13 radius, r < D.rho ∧
      (D.B = 9 ∨ D.B = 10 ∨ D.B = 11 ∨ D.B = 12) ∧
      (∀ i : Fin D.B, (Energy.Analytic.RadialStrictVoronoiCover.arc D) i < (gapCapQ : ℝ)) :=
  families_of_cover hc hr radius_le_limit

theorem actual_face_count {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    D.faces.card + D.B + 2 = 2 * D.m :=
  Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half

/-- Four rods through a common center face yield the short-chord dichotomy in turns. -/
theorem four_rod_cap {u v ρ : ℝ} {a w b : Point}
    (hρ : ρ < (limitQ : ℝ))
    (hstart : length (vsub (boundaryPoint v) a) ≤ ρ)
    (hfirst : length (vsub a w) ≤ ρ) (hsecond : length (vsub w b) ≤ ρ)
    (hstop : length (vsub b (boundaryPoint u)) ≤ ρ)
    (horder : 0 ≤ v-u) (hspan : v-u ≤ 1) :
    v-u ≤ (chordCapQ : ℝ) ∨ 1-(chordCapQ : ℝ) ≤ v-u := by
  have hdist : length (vsub (boundaryPoint v) (boundaryPoint u)) ≤ 4*ρ := by
    linarith [length_vsub_triangle (boundaryPoint v) a (boundaryPoint u),
      length_vsub_triangle a w (boundaryPoint u), length_vsub_triangle w b (boundaryPoint u)]
  have hlen := length_nonneg (vsub (boundaryPoint v) (boundaryPoint u))
  have hsq : length (vsub (boundaryPoint v) (boundaryPoint u))^2 =
      4*(Real.sin (Real.pi*(v-u)))^2 := by
    rw [length_sq]
    exact boundaryPoint_chord_sq v u
  have hsin : 0 ≤ Real.sin (Real.pi*(v-u)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le horder)
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hspan)])
  have hlenEq : length (vsub (boundaryPoint v) (boundaryPoint u)) =
      2*Real.sin (Real.pi*(v-u)) := by nlinarith
  have hs := chord_sine
  rw [Rat.cast_mul, Rat.cast_ofNat] at hs
  have hl : Real.sin (Real.pi*(v-u)) < Real.sin (Real.pi*(chordCapQ : ℝ)) := by linarith
  have hmono (x : ℝ) (hx : (chordCapQ : ℝ) ≤ x) (hhalf : x ≤ 1/2) :
      Real.sin (Real.pi*(chordCapQ : ℝ)) ≤ Real.sin (Real.pi*x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by have hp : 0 ≤ Real.pi*(chordCapQ : ℝ) := mul_nonneg Real.pi_pos.le (by norm_num [chordCapQ])
          linarith [Real.pi_pos])
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hhalf)])
      (mul_le_mul_of_nonneg_left hx Real.pi_pos.le)
  by_contra! hn
  by_cases hmid : v-u ≤ 1/2
  · exact (not_lt_of_ge (hmono (v-u) hn.1.le hmid)) hl
  · have hc := hmono (1-(v-u)) (by linarith [hn.2]) (by linarith)
    rw [mul_sub, mul_one, Real.sin_pi_sub] at hc
    exact (not_lt_of_ge hc) hl

/-- If both arcs of a four-rod chord are too short to be the long arc, the gap vector is impossible. -/
theorem direct_exclusion {u : ℝ} (h : u ≤ (chordCapQ : ℝ) ∨ 1-(chordCapQ : ℝ) ≤ u)
    (hf : u < 1-(chordCapQ : ℝ)) (hb : 1-u < 1-(chordCapQ : ℝ)) : False := by
  rcases h with h | h
  · linarith
  · linarith

end DiskCovering.N13.Lower.Classification.Reduction
