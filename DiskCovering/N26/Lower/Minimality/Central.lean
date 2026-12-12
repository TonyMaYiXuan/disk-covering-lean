module

public import DiskCovering.N26.Lower.Exact.Threshold
public import DiskCovering.Proof.FixedWheelExclusion
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.Exact.Interval.InverseTrigUpper

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper noStrictCover_of_le_count)
open DiskCovering.Proof (NoStrictCover no_strict_cover_of_wheel)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

def wheelRadius : ℝ := 1 / (1 + 2 * Real.cos (2 * Real.pi / 7))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wheel_scalar_checks :
    Exact.Interval.RationalTrig.checkCosTurn (1/7) (623/1000) (624/1000) = true ∧
    Exact.Interval.InverseTrigUpper.asinCheck (9/20) (467/1000) = true ∧
    Exact.Interval.InverseTrigUpper.asinCheck (9/10) (28/25) = true := by
  decide +kernel

private theorem wheel_radius_bounds : (4:ℝ)/9 < wheelRadius ∧ wheelRadius < 9/20 := by
  obtain ⟨hlo, hhi⟩ := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ wheel_scalar_checks.1
  norm_num at hlo hhi
  have he : 2 * Real.pi * (1 / 7 : ℝ) = 2 * Real.pi / 7 := by ring
  simp only [he] at hlo hhi
  have hp : 0 < 1 + 2 * Real.cos (2 * Real.pi / 7) := by linarith
  unfold wheelRadius
  constructor
  · apply (lt_div_iff₀ hp).2
    linarith
  · apply (div_lt_iff₀ hp).2
    linarith

private theorem wheel_arc_bounds :
    6 * Real.arcsin wheelRadius < Real.pi ∧
    4 * Real.arcsin wheelRadius + Real.arcsin (2 * wheelRadius) < Real.pi := by
  have hr := wheel_radius_bounds.2
  have ha := Exact.Interval.InverseTrigUpper.asin_sound wheel_scalar_checks.2.1 (x := wheelRadius)
    (by push_cast; linarith)
  have hb := Exact.Interval.InverseTrigUpper.asin_sound wheel_scalar_checks.2.2 (x := 2 * wheelRadius)
    (by push_cast; linarith)
  push_cast at ha hb
  constructor <;> linarith [Real.pi_gt_three]

/-- Eight original centers cannot strictly beat the seven-rim regular-wheel radius. -/
theorem noStrictCover_eight_wheel : NoStrictCover 8 wheelRadius := by
  obtain ⟨hlo, hhi⟩ := wheel_radius_bounds
  have hh : wheelRadius < 1/2 := by linarith
  apply no_strict_cover_of_wheel (k := 7) (hk := by decide) hh
  · intro c r hc hr
    apply Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity.strict_cover_normalized_wheel_class
      (by decide) hc hr hh
    · simpa using wheel_arc_bounds.1
    · norm_num
      linarith [wheel_arc_bounds.2]
  · intro D hD
    apply Geometry.Wheel.FiniteWheelArea.no_strict_regular_wheel (by decide : 6 ≤ 7)
      (by linarith : (789:ℝ)/2000 ≤ wheelRadius) hh _ hD
    have hp : 0 < 1 + 2 * Real.cos (2 * Real.pi / 7) := by
      have hh' : 0 < wheelRadius := by linarith
      exact one_div_pos.mp (by simpa only [wheelRadius] using hh')
    change (1 / (1 + 2 * Real.cos (2 * Real.pi / 7))) *
      (1 + 2 * Real.cos (2 * Real.pi / 7)) = 1
    field_simp [ne_of_gt hp]

/-- The fixed rational radius used after rescaling the closed central disk. -/
theorem noStrictCover_eight_four_ninths : NoStrictCover 8 (4/9) := by
  intro c r hc hr
  exact noStrictCover_eight_wheel c r hc (hr.trans wheel_radius_bounds.1)

/-- Counts the non-boundary sites of the actual input family. -/
theorem nine_le_interior_count {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < workingUpper) :
    9 ≤ (Geometry.Rod.TwoLayerBoundaryCount.interiorSites c).card := by
  let L : ℝ := 9 * workingUpper / 4
  have hL0 : 0 < L := by norm_num [L, workingUpper]
  have hL1 : L ≤ 1 := by norm_num [L, workingUpper]
  have hwall : L + 2*r < 1 := by
    dsimp [L, workingUpper] at *
    linarith
  have hsmall : r / L < 4/9 := by
    apply (div_lt_iff₀ hL0).2
    have hscale : (4/9:ℝ) * L = workingUpper := by dsimp [L]; ring
    rwa [hscale]
  have hcentral := central_cover hc hL0 hL1 hwall
  by_contra! hfew
  have hcount : (interiorSites c).card ≤ 8 := by omega
  exact noStrictCover_of_le_count hcount noStrictCover_eight_four_ninths
    (centralCenters c L) (r/L) hcentral hsmall

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem thirteen_arc_check :
    Exact.Interval.RationalTrig.checkSinTurn ((1/13)/2) (239/1000) 1 = true := by
  decide +kernel

theorem cap_lt_sin_thirteenth : workingUpper < Real.sin (Real.pi * (1/13 : ℝ)) := by
  have hs := Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check thirteen_arc_check
    (upper := (234700091 / 1000000000 : ℚ)) (by norm_num)
  simpa only [workingUpper, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hs

theorem fourteen_le_owner_count {n : ℕ} (D : RadialStrictVoronoiCover n workingUpper) :
    14 ≤ D.B := by
  have hcap := (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num : (0 : ℝ) ≤ 1/13)
    (D.rho_lt.trans cap_lt_sin_thirteenth)
  exact (Energy.Analytic.RadialStrictVoronoiCover.boundary_count_gt D (k := 13)) (by norm_num) hcap (by norm_num)

/-- Any strict competitor at this cap has at least 23 original input labels. -/
theorem twenty_three_le_count {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < workingUpper) : 23 ≤ n := by
  obtain ⟨D,_⟩ := reduce_strict_radial_voronoi_cover hc hr workingUpper_lt_half
  have hB := fourteen_le_owner_count D
  have hI := nine_le_interior_count D.covering D.rho_lt
  have hsplit := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card D.center
  have howners := D.boundary.count_eq_boundary_card
  change 14 ≤ D.boundary.count at hB
  have hbudget := D.within_budget
  omega

theorem noStrictCover_at_most_twenty_two {n : ℕ} (hn : n ≤ 22) :
    NoStrictCover n workingUpper := by
  intro c r hc hr
  have hcount := twenty_three_le_count hc hr
  omega

end
end DiskCovering.N26.Lower.Minimality
