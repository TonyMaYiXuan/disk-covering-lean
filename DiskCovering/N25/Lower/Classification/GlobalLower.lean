module

public import DiskCovering.N25.Lower.Classification.CaseCover
public import DiskCovering.N25.Lower.Classification.B14Exclusion
public import DiskCovering.N25.Lower.Classification.B15Exclusion
public import DiskCovering.N25.Lower.Classification.B16Exclusion

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.GlobalLower
open Root (radius)
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

theorem no_strict_cover : NoStrictCover 25 radius := by
  apply ClassifiedLower.no_strict_cover_of_cases actual_case_cover
  intro ρ k C _ hparent
  fin_cases k
  · exact DiskCovering.N25.Lower.Classification.B14Exclusion.impossible C (by simpa only [ParentRealization] using hparent)
  · exact DiskCovering.N25.Lower.Classification.B15Exclusion.impossible C (by simpa only [ParentRealization] using hparent)
  · exact DiskCovering.N25.Lower.Classification.B16Exclusion.impossible C (by simpa only [ParentRealization] using hparent)

/-- Every 25-center cover, without a genericity or distinctness premise,
has radius at least the stated exact radius. -/
theorem cover_lower_bound {c : Fin 25 → Point} {r : ℝ} (hc : covers 25 c r) : radius ≤ r :=
  le_of_not_gt (no_strict_cover c r hc)

theorem feasible_lower_bound {r : ℝ} (hr : feasible 25 r) : radius ≤ r :=
  lower_bound_of_no_strict_cover no_strict_cover hr

end DiskCovering.N25.Lower.Classification.GlobalLower
