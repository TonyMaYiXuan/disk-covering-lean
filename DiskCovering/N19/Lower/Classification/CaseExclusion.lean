module

public import DiskCovering.N19.Lower.Classification.CaseCover
public import DiskCovering.N19.Lower.Energy.Scalar.Actual

@[expose] public section

namespace DiskCovering.N19.Lower.Classification
open Root (radius)
open DiskCovering.Proof (NoStrictCover)

open DiskCovering.N19.Lower.Classification.Model

theorem exclude_case_of_hexagon (hhexagon : HexagonGoal) :
    ∀ ρ branch model, ρ < radius → CircleRealization ρ branch model → False := by
  intro ρ branch model _ hmodel
  cases branch with
  | firstFour => exact DiskCovering.N19.Lower.Energy.Scalar.Actual.scalar.2 model.1.raw model.2 hmodel
  | hexagon => exact hhexagon DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual model.1.raw model.2 hmodel

theorem no_strict_cover_of_hexagon (hhexagon : HexagonGoal) : NoStrictCover 19 radius :=
  actual_case_cover.no_strict_cover (exclude_case_of_hexagon hhexagon)

end DiskCovering.N19.Lower.Classification
