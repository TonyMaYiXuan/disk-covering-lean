module

public import DiskCovering.Proof.StrictCompetitor
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N26.Lower.Exact
open DiskCovering.Proof (NoStrictCover)

/-- Exact rational cap used by all twenty-six-disk comparison estimates. -/
noncomputable abbrev workingUpper : ℝ := 234700091 / 1000000000

theorem workingUpper_pos : 0 < workingUpper := by norm_num [workingUpper]

theorem workingUpper_lt_quarter : workingUpper < 1 / 4 := by norm_num [workingUpper]

theorem workingUpper_lt_half : workingUpper < 1 / 2 := by norm_num [workingUpper]

/-- Padding uses the original sites at the same radius, including for an empty input. -/
theorem noStrictCover_of_le_count {m n : ℕ} {R : ℝ} (hmn : m ≤ n)
    (h : NoStrictCover n R) : NoStrictCover m R := by
  intro c r covered below
  let padded : Fin n → Point := fun i =>
    if hi : i.val < m then c ⟨i.val, hi⟩ else (0, 0)
  refine h padded r ⟨covered.1, ?_⟩ below
  intro p hp
  obtain ⟨i, hi⟩ := covered.2 p hp
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, ?_⟩
  simpa [padded, i.isLt] using hi

end DiskCovering.N26.Lower.Exact
