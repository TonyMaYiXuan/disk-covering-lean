module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.Preparation
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
An actual normalized six-disk cover at the retained threshold has six boundary
cells.  Twenty-one equally spaced points avoid any appeal to an abstract
cyclic partition: each single lifted boundary arc contains at most four of
the points, including when the arc crosses the parameter seam.
-/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Geometry
open DiskCovering.Geometry.Basic (unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell closest_cell_exists unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open scoped BigOperators

noncomputable section

theorem radius_lt_sin_four_pi_div_twentyone :
    threshold < Real.sin (Real.pi * (4 / 21 : ℝ)) := by
  have hs := Real.sin_gt_sub_cube (x := (299 / 500 : ℝ)) (by norm_num)
  have hsin : (14 / 25 : ℝ) < Real.sin (299 / 500 : ℝ) := by nlinarith [hs]
  have hmono : Real.sin (299 / 500 : ℝ) <
      Real.sin (Real.pi * (4 / 21 : ℝ)) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_gt_d2])
  exact lt_trans radius_lt_fourteen_twentyfifths (lt_trans hsin hmono)

/-- A real arc shorter than four grid intervals contains at most four of
the 21 circle points, even if representatives differ by full turns. -/
private theorem grid_arc_card_le_four
    (s : Finset (Fin 21)) (lo hi : ℝ) (hspan : hi - lo < 4 / 21)
    (hrep : ∀ j ∈ s, ∃ v ∈ Set.Icc lo hi,
      boundaryPoint v = boundaryPoint ((j.val : ℝ) / 21)) :
    s.card ≤ 4 := by
  classical
  have rep (j : Fin 21) (hj : j ∈ s) :
      ∃ k : ℤ, lo ≤ (j.val : ℝ) / 21 + (k : ℝ) ∧
        (j.val : ℝ) / 21 + (k : ℝ) ≤ hi := by
    obtain ⟨v, hv, heq⟩ := hrep j hj
    obtain ⟨k, hk⟩ := boundaryPoint_eq_implies_int_turn heq
    refine ⟨k, ?_, ?_⟩ <;> linarith [hv.1, hv.2]
  let shift : Fin 21 → ℤ := fun j =>
    if hj : j ∈ s then Classical.choose (rep j hj) else 0
  let key : Fin 21 → ℤ := fun j => (j.val : ℤ) + 21 * shift j
  let first : ℤ := Int.ceil (21 * lo)
  have hkeymem : Set.MapsTo key (s : Set (Fin 21))
      (Finset.Ico first (first + 4) : Set ℤ) := by
    intro j hj
    have hj' : j ∈ s := hj
    have hk := Classical.choose_spec (rep j hj')
    have hklo : lo ≤ (j.val : ℝ) / 21 + (shift j : ℝ) := by
      simpa [shift, hj'] using hk.1
    have hkhi : (j.val : ℝ) / 21 + (shift j : ℝ) ≤ hi := by
      simpa [shift, hj'] using hk.2
    have hkeylo : 21 * lo ≤ (key j : ℝ) := by
      dsimp [key]
      push_cast
      nlinarith [hklo]
    have hkeyhi : (key j : ℝ) < (first : ℝ) + 4 := by
      have hfirst : 21 * lo ≤ (first : ℝ) := Int.le_ceil _
      dsimp [key]
      push_cast
      nlinarith [hkhi]
    apply Finset.mem_Ico.mpr
    constructor
    · exact Int.ceil_le.mpr hkeylo
    · have h : (key j : ℝ) < ((first + 4 : ℤ) : ℝ) := by
        simpa using hkeyhi
      exact_mod_cast h
  have hkeyinj : (s : Set (Fin 21)).InjOn key := by
    intro i _ j _ hij
    have hi : (i.val : ℤ) < 21 := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < 21 := by exact_mod_cast j.isLt
    have hi0 : 0 ≤ (i.val : ℤ) := by positivity
    have hj0 : 0 ≤ (j.val : ℤ) := by positivity
    dsimp [key] at hij
    apply Fin.ext
    omega
  have hc := Finset.card_le_card_of_injOn key hkeymem hkeyinj
  have hi : (Finset.Ico first (first + 4)).card = 4 := by
    simp [Int.card_Ico]
  simpa only [hi] using hc

/-- Every cell in an actual normalized six-disk cover at the retained
threshold has a nonempty intersection with the unit boundary. -/
theorem all_cells_meet_boundary {centers : Fin 6 → Point}
    (h : NormalizedCover centers threshold) :
    unitBoundaryCells centers = Finset.univ := by
  classical
  let sample : Fin 21 → Point := fun j => boundaryPoint ((j.val : ℝ) / 21)
  have hsample (j : Fin 21) : inUnitDisk (sample j) := by
    rw [unitDisk_iff]
    simp [sample, boundaryPoint_sqNorm]
  let owner : Fin 21 → Fin 6 := fun j =>
    Classical.choose (closest_cell_exists centers (sample j) (hsample j))
  have howner (j : Fin 21) : VoronoiCell centers (owner j) (sample j) :=
    Classical.choose_spec (closest_cell_exists centers (sample j) (hsample j))
  have howner_mem (j : Fin 21) : owner j ∈ unitBoundaryCells centers := by
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sample j, by simp [sample, boundaryPoint_sqNorm], howner j⟩
  have hfiber (i : Fin 6) (hi : i ∈ unitBoundaryCells centers) :
      ((Finset.univ : Finset (Fin 21)).filter (fun j => owner j = i)).card ≤ 4 := by
    obtain ⟨anchor, lo, upper, ha, hc, hlt, hspan, heq, hrep⟩ :=
      single_positive_boundary_arc h (by norm_num) (by norm_num)
        radius_lt_sin_four_pi_div_twentyone i hi
    apply grid_arc_card_le_four _ lo upper hspan
    intro j hj
    have hji : owner j = i := (Finset.mem_filter.mp hj).2
    have hjcell : VoronoiCell centers i (sample j) := by
      rw [← hji]
      exact howner j
    obtain ⟨v, hv, hpoint⟩ := hrep (sample j)
      (by simp [sample, boundaryPoint_sqNorm]) hjcell
    exact ⟨v, hv, by simpa [sample] using hpoint⟩
  have hsum : 21 = ∑ i ∈ unitBoundaryCells centers,
      ((Finset.univ : Finset (Fin 21)).filter (fun j => owner j = i)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 21)))
      (t := unitBoundaryCells centers) (f := owner)
      (fun j _ => howner_mem j))
  have hsumle : (∑ i ∈ unitBoundaryCells centers,
      ((Finset.univ : Finset (Fin 21)).filter (fun j => owner j = i)).card) ≤
      (unitBoundaryCells centers).card * 4 := by
    calc
      _ ≤ ∑ _i ∈ unitBoundaryCells centers, 4 :=
        Finset.sum_le_sum (fun i hi => hfiber i hi)
      _ = _ := by simp
  have hcardle : (unitBoundaryCells centers).card ≤ 6 := by
    simpa using Finset.card_le_univ (unitBoundaryCells centers)
  have hcard : (unitBoundaryCells centers).card = 6 := by omega
  apply (Finset.card_eq_iff_eq_univ (unitBoundaryCells centers)).mp
  simpa using hcard

/-- An arbitrary strict improvement transports to a genuine normalized
strict cover with all six labels on the unit boundary. -/
theorem strict_cover_has_six_boundary_cells
    {centers : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 centers r) (hr : r < threshold) :
    ∃ (σ : ℝ) (moved : Fin 6 → Point),
      r < σ ∧ σ < threshold ∧ covers 6 moved σ ∧
      NormalizedCover moved threshold ∧ unitBoundaryCells moved = Finset.univ := by
  obtain ⟨σ, moved, hrσ, hσR, hcover, hnorm, _⟩ :=
    strict_cover_has_single_boundary_arcs hc hr
  exact ⟨σ, moved, hrσ, hσR, hcover, hnorm, all_cells_meet_boundary hnorm⟩

end
end DiskCovering.N21.Lower.Classification.SixDisk.Geometry
