module

public import DiskCovering.N21.Lower.Classification.BoundaryBounds
public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)
    (hR : R ≤ (upperRadius : ℝ))

include hR

/-- Every strict competitor has at most fourteen real boundary owners.
The high-boundary case is excluded by the actual scaled central cover and
all three exhaustive six-disk rod-network exclusions. -/
theorem boundary_le_fourteen : D.B ≤ 14 := by
  by_contra hnot
  have hB : 15 ≤ D.B := by omega
  obtain ⟨hn,hc,hr⟩ := D.high_boundary_actual_six_cover hR hB
  have hl := DiskCovering.N21.Lower.Classification.SixDisk.cover_lower_bound_of_le_six hn hc
  exact (not_lt_of_ge hl) hr

theorem not_boundary_ge_fifteen (hB : 15 ≤ D.B) : False := by
  have hu := D.boundary_le_fourteen hR
  omega

/-- The exhaustive boundary-count split, derived from the original cover. -/
theorem boundary_cases : D.B = 12 ∨ D.B = 13 ∨ D.B = 14 := by
  have hl := D.twelve_le_boundary hR
  have hu := D.boundary_le_fourteen hR
  omega

end DiskCovering.N21.Lower.Classification.StrictVoronoiCover
