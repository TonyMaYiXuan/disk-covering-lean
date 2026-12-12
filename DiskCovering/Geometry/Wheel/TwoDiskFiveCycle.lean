module

public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-!

Five actual points whose consecutive distances exceed 2r cannot be covered
by two radius-r disks. The only finite gate is the 32 possible labelings of
a pentagon with two colors. The gate is proved by Lean kernel evaluation,
and its geometric semantics are explicit. A five-cycle supplies the odd cycle needed for the obstruction.
-/

namespace DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
open DiskCovering.Geometry.Basic (sqNorm sqNorm_nonneg vadd vsmul vsub)

/-- Exact squared diameter bound for two points belonging to one disk. -/
theorem same_disk_sqDist_le {r : ℝ} {p q c : Point}
    (hp : sqDist p c ≤ r ^ 2) (hq : sqDist q c ≤ r ^ 2) :
    sqDist p q ≤ 4 * r ^ 2 := by
  have hnonneg := sqNorm_nonneg (vsub (vadd p q) (vsmul 2 c))
  have hid : sqDist p q + sqNorm (vsub (vadd p q) (vsmul 2 c)) =
      2 * sqDist p c + 2 * sqDist q c := by
    unfold sqDist sqNorm vsub vadd vsmul
    ring
  nlinarith [hid, hnonneg, hp, hq]

/-- A separated pair must be assigned distinct actual covering disks. -/
theorem different_labels_of_far {r : ℝ} {p q : Point}
    {centers : Fin 2 → Point} {i j : Fin 2}
    (hfar : 4 * r ^ 2 < sqDist p q)
    (hp : sqDist p (centers i) ≤ r ^ 2)
    (hq : sqDist q (centers j) ≤ r ^ 2) : i ≠ j := by
  intro heq
  have hq' : sqDist q (centers i) ≤ r ^ 2 := by simpa only [heq] using hq
  exact (not_lt_of_ge (same_disk_sqDist_le hp hq')) hfar

/-- Closed finite obstruction: five adjacent inequalities on two labels.
Only 2^5 cases; no external solver result or native evaluation is needed. -/
theorem two_colors_not_five_cycle :
    ∀ a b c d e : Fin 2,
      a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
  intro a b c d e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide +kernel

/-- The finite gate is connected to genuine Euclidean squared distances. -/
theorem no_two_disk_cover_five_cycle {r : ℝ} (p : Fin 5 → Point)
    (h01 : 4 * r ^ 2 < sqDist (p 0) (p 1))
    (h12 : 4 * r ^ 2 < sqDist (p 1) (p 2))
    (h23 : 4 * r ^ 2 < sqDist (p 2) (p 3))
    (h34 : 4 * r ^ 2 < sqDist (p 3) (p 4))
    (h40 : 4 * r ^ 2 < sqDist (p 4) (p 0)) :
    ¬ ∃ centers : Fin 2 → Point,
      ∀ i : Fin 5, ∃ j : Fin 2, sqDist (p i) (centers j) ≤ r ^ 2 := by
  rintro ⟨centers, hcover⟩
  obtain ⟨i0, hi0⟩ := hcover 0
  obtain ⟨i1, hi1⟩ := hcover 1
  obtain ⟨i2, hi2⟩ := hcover 2
  obtain ⟨i3, hi3⟩ := hcover 3
  obtain ⟨i4, hi4⟩ := hcover 4
  exact two_colors_not_five_cycle i0 i1 i2 i3 i4
    (different_labels_of_far h01 hi0 hi1)
    (different_labels_of_far h12 hi1 hi2)
    (different_labels_of_far h23 hi2 hi3)
    (different_labels_of_far h34 hi3 hi4)
    (different_labels_of_far h40 hi4 hi0)

/-- The exact five edges needed from the eight residual points in the
8-outer/2-inner branch for n=10. No cyclic-order hypothesis is suppressed. -/
theorem no_two_disk_cover_eight_residual_points {r : ℝ} (p : Fin 8 → Point)
    (h03 : 4 * r ^ 2 < sqDist (p 0) (p 3))
    (h36 : 4 * r ^ 2 < sqDist (p 3) (p 6))
    (h61 : 4 * r ^ 2 < sqDist (p 6) (p 1))
    (h14 : 4 * r ^ 2 < sqDist (p 1) (p 4))
    (h40 : 4 * r ^ 2 < sqDist (p 4) (p 0)) :
    ¬ ∃ centers : Fin 2 → Point,
      ∀ i : Fin 8, ∃ j : Fin 2, sqDist (p i) (centers j) ≤ r ^ 2 := by
  rintro ⟨centers, hcover⟩
  let q : Fin 5 → Point := ![p 0, p 3, p 6, p 1, p 4]
  apply no_two_disk_cover_five_cycle q h03 h36 h61 h14 h40
  refine ⟨centers, ?_⟩
  intro i
  fin_cases i
  · simpa [q] using hcover 0
  · simpa [q] using hcover 3
  · simpa [q] using hcover 6
  · simpa [q] using hcover 1
  · simpa [q] using hcover 4

end DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
