module

public import DiskCovering.Geometry.Radial.RadialArcCapacity
public import DiskCovering.Geometry.Basic.Irredundant
public import DiskCovering.Geometry.Basic.Projection

@[expose] public section

/-!
Two elementary cardinality obstructions, independent of a disk count or an
algebraic root.  The central-disk barrier uses a strict margin L + 2r < 1.
Consequently it covers the CLOSED central disk directly, without interchanging
an open-disk statement with a closed-disk assertion.
-/

namespace DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle restrictCenters sqNorm_scale unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Radial.RadialNormalization
open Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators
noncomputable section

/-- At a radius strictly below one half, every finite cover has at least
eight centers. -/
theorem eight_le_of_cover_lt_half {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r < 1/2) : 8 ≤ n := by
  obtain ⟨σ, moved, _hrσ, hσhalf, hnorm⟩ :=
    strict_cover_has_radial_general_position hc hr (by norm_num)
  obtain ⟨C⟩ := boundaryCycle_exists hnorm hσhalf
  have hupper : C.count < n :=
    Radial.UnitDiskVoronoi.RadialArcCapacity.boundary_count_lt_center_count C hnorm hσhalf
  have hsum : (∑ i : Fin C.count, C.halfArc i) <
      (∑ _i : Fin C.count, Real.pi / 6) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact (C.halfArc_lt_pi_div_six hnorm hσhalf i).le
    · let i : Fin C.count := ⟨0, C.count_pos⟩
      exact ⟨i, Finset.mem_univ i, C.halfArc_lt_pi_div_six hnorm hσhalf i⟩
  have hsum' : Real.pi < (C.count : ℝ) * (Real.pi / 6) := by
    simpa [C.halfArc_sum] using hsum
  have hcount : 7 ≤ C.count := by
    by_contra hnot
    have hle : C.count ≤ 6 := by omega
    have hleR : (C.count : ℝ) ≤ 6 := by exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right hleR
      (show 0 ≤ Real.pi / 6 by positivity)
    nlinarith [Real.pi_pos]
  omega

theorem length_vsub_zero (p : Point) : length (vsub p (0, 0)) = length p := by
  simp [vsub]

theorem length_zero_vsub (p : Point) : length (vsub (0, 0) p) = length p := by
  rw [length_vsub_swap, length_vsub_zero]

theorem length_le_radius_of_sqDist_le {p q : Point} {r : ℝ}
    (hr : 0 ≤ r) (hpq : sqDist p q ≤ r ^ 2) : length (vsub p q) ≤ r :=
  length_le_of_sq_le hr hpq

/-- A disk serving an actual boundary Voronoi cell has a genuine unit-point
contact and hence its center is at distance at least 1-r from the origin. -/
theorem boundary_center_far {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) {i : Fin n} (hi : i ∈ unitBoundaryCells c) :
    1 - r ≤ length (c i) := by
  classical
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨q, hq, hcell⟩ := hi
  have hqLen : length q = 1 := by
    have hn := length_nonneg q
    have he := length_sq q
    nlinarith
  have hqc := length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc hcell)
  have ht := length_vsub_triangle q (c i) (0, 0)
  rw [length_vsub_zero, length_vsub_zero, hqLen] at ht
  linarith

/-- The boundary-owned disks cannot serve any point of this closed central
disk.  The actual covering disk is therefore an interior-owned disk. -/
theorem central_point_has_interior_owner {n : ℕ} {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL : L ≤ 1) (hmargin : L + 2 * r < 1)
    {x : Point} (hx : length x ≤ L) :
    ∃ i : Fin n, i ∉ unitBoundaryCells c ∧ sqDist x (c i) ≤ r ^ 2 := by
  have hxUnit : inUnitDisk x := by
    apply (unitDisk_iff x).mpr
    have hx0 := length_nonneg x
    have hx1 := hx.trans hL
    nlinarith [length_sq x]
  obtain ⟨i, hi⟩ := hc.2 x hxUnit
  refine ⟨i, ?_, hi⟩
  intro hboundary
  have hfar := boundary_center_far hc hboundary
  have hnear := length_le_radius_of_sqDist_le hc.1 hi
  have ht := length_vsub_triangle (c i) x (0, 0)
  rw [length_vsub_zero, length_vsub_zero, length_vsub_swap (c i) x] at ht
  linarith

def interiorSites {n : ℕ} (c : Fin n → Point) : Finset (Fin n) :=
  Finset.univ \ unitBoundaryCells c

theorem mem_interiorSites {n : ℕ} {c : Fin n → Point} {i : Fin n} :
    i ∈ interiorSites c ↔ i ∉ unitBoundaryCells c := by
  classical
  simp [interiorSites]

def centralCenters {n : ℕ} (c : Fin n → Point) (L : ℝ) :
    Fin (interiorSites c).card → Point :=
  fun i => vsmul (1 / L) (restrictCenters c (interiorSites c) i)

/-- A rescaled, actual cover of the whole central disk by the interior labels.
The labels are a bijective restriction, so the cardinality is exact. -/
theorem central_cover {n : ℕ} {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hmargin : L + 2 * r < 1) :
    covers (interiorSites c).card (centralCenters c L) (r / L) := by
  classical
  refine ⟨div_nonneg hc.1 hL0.le, ?_⟩
  intro p hp
  let x := vsmul L p
  have hx : length x ≤ L := by
    apply length_le_of_sq_le hL0.le
    dsimp [x]
    rw [sqNorm_scale]
    have hpNorm := (unitDisk_iff p).mp hp
    nlinarith [mul_le_mul_of_nonneg_left hpNorm (sq_nonneg L)]
  obtain ⟨i, hi, hdist⟩ := central_point_has_interior_owner hc hL1 hmargin hx
  have himem : i ∈ interiorSites c := mem_interiorSites.mpr hi
  let j : Fin (interiorSites c).card := (interiorSites c).equivFin ⟨i, himem⟩
  have hj : centralCenters c L j = vsmul (1 / L) (c i) := by
    simp [centralCenters, restrictCenters, j]
  refine ⟨j, ?_⟩
  rw [hj]
  have heq : sqDist p (vsmul (1 / L) (c i)) = sqDist x (c i) / L ^ 2 := by
    dsimp [x, sqDist, vsmul]
    field_simp [ne_of_gt hL0]
  rw [heq, div_pow]
  exact div_le_div_of_nonneg_right hdist (sq_nonneg L)

theorem boundary_card_add_interior_card {n : ℕ} (c : Fin n → Point) :
    (unitBoundaryCells c).card + (interiorSites c).card = n := by
  classical
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (unitBoundaryCells c))
  simpa [interiorSites, Nat.add_comm] using h

/-- If the closed central disk has radius greater than 2r, it needs at least
eight interior disks.  This is valid for arbitrary centers and overlaps. -/
theorem eight_interior_of_central_margin {n : ℕ} {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hmargin : L + 2 * r < 1) (hlarge : 2 * r < L) :
    8 ≤ (interiorSites c).card := by
  apply eight_le_of_cover_lt_half (central_cover hc hL0 hL1 hmargin)
  exact (div_lt_iff₀ hL0).mpr (by linarith)

theorem boundary_add_eight_le {n : ℕ} {c : Fin n → Point} {r R : ℝ}
    (hc : covers n c r) (hrR : r < R) (hR : R < 1/4) :
    (unitBoundaryCells c).card + 8 ≤ n := by
  have hR0 : 0 < R := hc.1.trans_lt hrR
  have hinner := eight_interior_of_central_margin (L := 1 - 2 * R) hc
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hcount := boundary_card_add_interior_card c
  omega

end
end DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
