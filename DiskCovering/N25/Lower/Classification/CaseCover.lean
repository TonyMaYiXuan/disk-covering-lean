module

public import DiskCovering.N25.Lower.Classification.B17Exclusion
public import DiskCovering.N25.Lower.Classification.ClassifiedLower
public import DiskCovering.Proof.RadialCaseCover

@[expose] public section

namespace DiskCovering.N25.Lower.Classification
open Root (radius_lt_quarter)
open DiskCovering.Proof (StrictCaseCover)

theorem actual_case_cover : ClassifiedLower.CaseCoverGoal := by
  apply Proof.StrictCaseCover.of_prepared_radial (lt_trans radius_lt_quarter (by norm_num))
  intro ρ cover hρ
  let C := Prepared25.ofRadial cover hρ
  rcases B17Exclusion.boundary_parent C with h | h | h
  · exact ⟨0, C, h⟩
  · exact ⟨1, C, h⟩
  · exact ⟨2, C, h⟩

end DiskCovering.N25.Lower.Classification
