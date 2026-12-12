module

public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

/-!
The central Voronoi barrier, with its actual site labels.

The union of the interior cells contains a closed central disk and misses
the unit circle.  Every frontier point is shared with a boundary cell.
The last point on each ray therefore belongs to a shell disk.  Projecting
both that point and its center gives a genuine cover of the central circle.
No connectedness, polygonal model, or prescribed internal graph is assumed.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Radial (length_vsmul_nonneg radialProjectionAt radialProjectionAt_nonexpansive radialProjectionAt_ray)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle restrictCenters sqNorm sqNorm_scale unitDisk_iff vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le closest_cell_exists unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

def shellSites {n : ℕ} (c : Fin n → Point) : Finset (Fin n) :=
  (interiorSites c).filter fun i =>
    ∃ o ∈ unitBoundaryCells c, VoronoiAdjacent c i o

def deepSites {n : ℕ} (c : Fin n → Point) : Finset (Fin n) :=
  interiorSites c \ shellSites c

def interiorRegion {n : ℕ} (c : Fin n → Point) : Set Point :=
  ⋃ i, if i ∈ interiorSites c then {p | VoronoiCell c i p} else ∅

theorem mem_interiorRegion {n : ℕ} {c : Fin n → Point} {x : Point} :
    x ∈ interiorRegion c ↔ ∃ i, i ∉ unitBoundaryCells c ∧ VoronoiCell c i x := by
  classical
  simp [interiorRegion, mem_interiorSites]

theorem interiorRegion_closed {n : ℕ} (c : Fin n → Point) :
    IsClosed (interiorRegion c) := by
  classical
  unfold interiorRegion
  apply isClosed_iUnion_of_finite
  intro i
  by_cases hi : i ∈ interiorSites c <;> simp [hi, voronoiCell_isClosed]

theorem interiorRegion_strict_unit {n : ℕ} {c : Fin n → Point} {x : Point}
    (hx : x ∈ interiorRegion c) : sqNorm x < 1 := by
  obtain ⟨i, hi, hcell⟩ := mem_interiorRegion.mp hx
  have hle : sqNorm x ≤ 1 := (unitDisk_iff x).mp hcell.1
  apply lt_of_le_of_ne hle
  intro heq
  apply hi
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, heq, hcell⟩

theorem central_disk_subset {n : ℕ} [NeZero n] {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL : L ≤ 1) (hmargin : L+2*r < 1)
    {x : Point} (hx : length x ≤ L) : x ∈ interiorRegion c := by
  have hxUnit : inUnitDisk x := by
    apply (unitDisk_iff x).mpr
    nlinarith [length_sq x, length_nonneg x]
  obtain ⟨i, hi⟩ := closest_cell_exists c x hxUnit
  apply mem_interiorRegion.mpr
  refine ⟨i, ?_, hi⟩
  intro hib
  have hfar := boundary_center_far hc hib
  have hnear := length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc hi)
  have ht := length_vsub_triangle (c i) x (0,0)
  rw [length_vsub_zero, length_vsub_zero, length_vsub_swap (c i) x] at ht
  linarith

theorem shell_far {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) {i : Fin n} (hi : i ∈ shellSites c) :
    1-3*r ≤ length (c i) := by
  classical
  obtain ⟨_hi, o, ho, _hne, x, hxi, hxo⟩ := Finset.mem_filter.mp hi
  have hfar := boundary_center_far hc ho
  have hxi' := length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc hxi)
  have hxo' := length_le_radius_of_sqDist_le hc.1 (cell_distance_le hc hxo)
  have htriangle := length_vsub_triangle (c o) x (c i)
  rw [length_vsub_swap (c o) x] at htriangle
  have htoOrigin := length_vsub_triangle (c o) (c i) (0,0)
  rw [length_vsub_zero, length_vsub_zero] at htoOrigin
  linarith

theorem frontier_has_shell {n : ℕ} [NeZero n] {c : Fin n → Point}
    {x : Point} (hx : x ∈ frontier (interiorRegion c)) :
    ∃ i ∈ shellSites c, VoronoiCell c i x := by
  classical
  have hxK : x ∈ interiorRegion c := by
    have h := hx.1
    rwa [(interiorRegion_closed c).closure_eq] at h
  obtain ⟨i, hi, hix⟩ := mem_interiorRegion.mp hxK
  have houter : ∃ o ∈ unitBoundaryCells c, VoronoiCell c o x := by
    by_contra! hnone
    let outside : Set Point :=
      ⋃ o, if o ∈ unitBoundaryCells c then {p | VoronoiCell c o p} else ∅
    have houtclosed : IsClosed outside := by
      unfold outside
      apply isClosed_iUnion_of_finite
      intro o
      by_cases ho : o ∈ unitBoundaryCells c <;> simp [ho, voronoiCell_isClosed]
    have hmemOutside (p : Point) :
        p ∈ outside ↔ ∃ o ∈ unitBoundaryCells c, VoronoiCell c o p := by
      simp [outside]
    let V : Set Point := {p | sqNorm p < 1} ∩ outsideᶜ
    have hVopen : IsOpen V :=
      (isOpen_lt (by fun_prop [sqNorm]) continuous_const).inter houtclosed.isOpen_compl
    have hxV : x ∈ V := by
      refine ⟨interiorRegion_strict_unit hxK, ?_⟩
      intro hxO
      obtain ⟨o, ho, hxcell⟩ := (hmemOutside x).mp hxO
      exact hnone o ho hxcell
    have hVK : V ⊆ interiorRegion c := by
      intro p hp
      have hpD : inUnitDisk p := (unitDisk_iff p).mpr hp.1.le
      obtain ⟨j, hj⟩ := closest_cell_exists c p hpD
      apply mem_interiorRegion.mpr
      refine ⟨j, ?_, hj⟩
      intro hjO
      exact hp.2 ((hmemOutside p).mpr ⟨j, hjO, hj⟩)
    have hxInt : x ∈ interior (interiorRegion c) :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hVopen.mem_nhds hxV) hVK)
    exact hx.2 hxInt
  obtain ⟨o, ho, hox⟩ := houter
  have hio : i ≠ o := by
    intro heq
    apply hi
    simpa only [heq] using ho
  refine ⟨i, Finset.mem_filter.mpr ⟨mem_interiorSites.mpr hi, o, ho, hio, x, hix, hox⟩,
    hix⟩

/-- The last point of the actual cell union on a ray.  Closedness supplies
the endpoint; an interior endpoint would extend to a larger parameter. -/
theorem ray_frontier {n : ℕ} [NeZero n] {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L+2*r < 1)
    (u : Point) (hu : sqNorm u = 1) :
    ∃ t, L ≤ t ∧ vsmul t u ∈ frontier (interiorRegion c) := by
  let T : Set ℝ := Set.Icc 0 1 ∩ (fun t : ℝ => vsmul t u) ⁻¹' interiorRegion c
  have hcont : Continuous (fun t : ℝ => vsmul t u) := by fun_prop [vsmul]
  have hcompact : IsCompact T :=
    isCompact_Icc.inter_right ((interiorRegion_closed c).preimage hcont)
  have hlenU : length u = 1 := by nlinarith [length_sq u, length_nonneg u]
  have hLmem : L ∈ T := by
    refine ⟨⟨hL0.le, hL1⟩, central_disk_subset hc hL1 hmargin ?_⟩
    rw [length_vsmul_nonneg _ _ hL0.le, hlenU, mul_one]
  obtain ⟨t, ht, hmax⟩ := hcompact.exists_isMaxOn ⟨L, hLmem⟩ continuousOn_id
  have hmax' : ∀ s ∈ T, s ≤ t := by
    intro s hs
    simpa only [id_eq] using (isMaxOn_iff.mp hmax s hs)
  have htL : L ≤ t := hmax' L hLmem
  have htK : vsmul t u ∈ interiorRegion c := ht.2
  have ht1 : t < 1 := by
    have hn := interiorRegion_strict_unit htK
    rw [sqNorm_scale, hu, mul_one] at hn
    nlinarith [ht.1.1]
  refine ⟨t, htL, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [(interiorRegion_closed c).closure_eq]
    exact htK
  · intro hint
    let V : Set ℝ := (fun s : ℝ => vsmul s u) ⁻¹' interior (interiorRegion c)
    have hopen : IsOpen V := isOpen_interior.preimage hcont
    obtain ⟨s, hts, hs1, hsV⟩ :=
      Circle.CircleArcConvexity.exists_right_mem_open hopen hint ht1
    have hsinside : vsmul s u ∈ interior (interiorRegion c) := hsV
    have hsregion : vsmul s u ∈ interiorRegion c :=
      (interior_subset : interior (interiorRegion c) ⊆ interiorRegion c) hsinside
    have hsT : s ∈ T :=
      ⟨⟨le_trans ht.1.1 hts.le, hs1.le⟩, hsregion⟩
    exact (not_lt_of_ge (hmax' s hsT)) hts

def projectedShellCenters {n : ℕ} (c : Fin n → Point) (L : ℝ) :
    Fin (shellSites c).card → Point := fun j =>
  vsmul (1/L) (radialProjectionAt L (restrictCenters c (shellSites c) j))

/-- A cover of the WHOLE central circle by the original shell labels after
one common radial projection.  No per-edge copies of centers are created. -/
theorem projected_shell_circle_cover {n : ℕ} [NeZero n]
    {c : Fin n → Point} {r L : ℝ} (hc : covers n c r)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L+2*r < 1) :
    ∀ u : Point, sqNorm u = 1 →
      ∃ j, sqDist u (projectedShellCenters c L j) ≤ (r/L)^2 := by
  classical
  intro u hu
  obtain ⟨t, htL, hfront⟩ := ray_frontier hc hL0 hL1 hmargin u hu
  obtain ⟨i, hi, hcell⟩ := frontier_has_shell hfront
  have hdist := cell_distance_le hc hcell
  have hproj := radialProjectionAt_nonexpansive hL0 (vsmul t u) (c i)
  rw [radialProjectionAt_ray hL0 htL hu] at hproj
  have hprojDist : sqDist (vsmul L u) (radialProjectionAt L (c i)) ≤ r^2 :=
    hproj.trans hdist
  let j : Fin (shellSites c).card := (shellSites c).equivFin ⟨i, hi⟩
  have hj : projectedShellCenters c L j = vsmul (1/L) (radialProjectionAt L (c i)) := by
    simp [projectedShellCenters, restrictCenters, j]
  refine ⟨j, ?_⟩
  rw [hj]
  have hscaled : sqDist u (vsmul (1/L) (radialProjectionAt L (c i))) =
      sqDist (vsmul L u) (radialProjectionAt L (c i))/L^2 := by
    unfold sqDist vsmul
    field_simp [ne_of_gt hL0]

  rw [hscaled, div_pow]
  exact div_le_div_of_nonneg_right hprojDist (sq_nonneg L)

theorem seven_shell {n : ℕ} [NeZero n] {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L+2*r < 1)
    (hsmall : 4*(r/L)^2 < 431/500) : 7 ≤ (shellSites c).card :=
  Circle.CircleSampleCount.seven_le_of_circle_cover (projectedShellCenters c L) hsmall
    (projected_shell_circle_cover hc hL0 hL1 hmargin)

theorem deep_contains_origin {n : ℕ} [NeZero n] {c : Fin n → Point} {r L : ℝ}
    (hc : covers n c r) (hr : r < 1/4)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L+2*r < 1) :
    ∃ i ∈ deepSites c, VoronoiCell c i (0,0) := by
  classical
  have hzero : (0,0) ∈ interiorRegion c :=
    central_disk_subset hc hL1 hmargin (by simpa [length, sqNorm] using hL0.le)
  obtain ⟨i, hi, hcell⟩ := mem_interiorRegion.mp hzero
  have hcenter : length (c i) ≤ r := length_le_of_sq_le hc.1
    (by simpa [sqDist, sqNorm] using cell_distance_le hc hcell)
  have hnotShell : i ∉ shellSites c := by
    intro hshell
    have hfar := shell_far hc hshell
    linarith
  exact ⟨i, Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr hi, hnotShell⟩, hcell⟩

theorem shell_card_add_deep_card {n : ℕ} (c : Fin n → Point) :
    (shellSites c).card+(deepSites c).card = (interiorSites c).card := by
  classical
  have hsub : shellSites c ⊆ interiorSites c := Finset.filter_subset _ _
  simpa [deepSites, Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hsub


end
end DiskCovering.Geometry.CentralPatch.CentralBarrier
