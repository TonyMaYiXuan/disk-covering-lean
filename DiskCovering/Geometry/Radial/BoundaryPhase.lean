module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

namespace DiskCovering.Geometry.Radial.BoundaryPhase
open DiskCovering.Geometry.Basic (length sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators

noncomputable section

/-- Consecutive differences of a lifted boundary angle, including the step to the next lap. -/
def gap (b : ℕ) (turn : ℕ → ℝ) (i : Fin b) : ℝ :=
  turn (i.val + 1) - turn i.val

theorem prefix_gap (b : ℕ) (turn : ℕ → ℝ) (k : ℕ) (hk : k ≤ b) :
    (∑ i : Fin b, if i.val < k then gap b turn i else 0) = turn k - turn 0 := by
  change (∑ i : Fin b, (fun j : ℕ => if j < k then turn (j + 1) - turn j else 0) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then turn (j + 1) - turn j else 0) b,
    ← Finset.sum_filter]
  have hfilter : (Finset.range b).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.sum_range_sub]

theorem sum_gap_of_period {b : ℕ} {turn : ℕ → ℝ} (h : turn b = turn 0 + 1) :
    (∑ i : Fin b, gap b turn i) = 1 := by
  simpa only [Fin.isLt, ite_true, h, add_sub_cancel_left] using prefix_gap b turn b le_rfl

theorem rotate_to_origin (t u : ℝ) :
    rotatePoint (-t) (boundaryPoint u) = boundaryPoint (u - t) := by
  rw [rotatePoint_boundaryPoint, sub_eq_add_neg]

theorem rotate_to_prefix (b : ℕ) (turn : ℕ → ℝ) (k : ℕ) (hk : k ≤ b) :
    rotatePoint (-turn 0) (boundaryPoint (turn k)) =
      boundaryPoint (∑ i : Fin b, if i.val < k then gap b turn i else 0) := by
  rw [rotate_to_origin, prefix_gap b turn k hk]

theorem sqDist_rotatePoint (t : ℝ) (p q : Point) :
    sqDist (rotatePoint t p) (rotatePoint t q) = sqDist p q := by
  change sqNorm (vsub (rotatePoint t p) (rotatePoint t q)) = sqNorm (vsub p q)
  rw [rotatePoint_vsub, sqNorm_rotatePoint]

theorem length_vsub_eq_of_sqDist_eq {p q a b : Point} (h : sqDist p q = sqDist a b) :
    length (vsub p q) = length (vsub a b) :=
  congrArg Real.sqrt h

end
end DiskCovering.Geometry.Radial.BoundaryPhase
