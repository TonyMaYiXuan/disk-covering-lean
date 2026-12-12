module

public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N25.Lower.Classification

def ParentRealization (ρ : ℝ) (k : Fin 3) (model : Prepared25 ρ) : Prop :=
  model.boundary.count = 14 + k.val

namespace ClassifiedLower
open Root (radius)
open DiskCovering.Proof (NoStrictCover StrictCaseCover)

abbrev CaseCoverGoal : Prop := StrictCaseCover 25 radius ParentRealization

abbrev CaseExclusionGoal : Prop :=
  ∀ ρ k model, ρ < radius → ParentRealization ρ k model → False

theorem no_strict_cover_of_cases
    (classify : CaseCoverGoal) (exclude : CaseExclusionGoal) : NoStrictCover 25 radius :=
  classify.no_strict_cover exclude

end ClassifiedLower

end DiskCovering.N25.Lower.Classification
