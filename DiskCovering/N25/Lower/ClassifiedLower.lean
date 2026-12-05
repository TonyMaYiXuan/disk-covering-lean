module

public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N25.Classification

def ParentRealization (ρ : ℝ) (k : Fin 3) (model : Prepared25 ρ) : Prop :=
  model.boundary.count = 14 + k.val

end DiskCovering.N25.Classification

namespace DiskCovering.N25.ClassifiedLower

open Classification

abbrev CaseCoverGoal : Prop := StrictCaseCover 25 radius ParentRealization

abbrev CaseExclusionGoal : Prop :=
  ∀ ρ k model, ρ < radius → ParentRealization ρ k model → False

theorem no_strict_cover_of_cases
    (classify : CaseCoverGoal) (exclude : CaseExclusionGoal) : NoStrictCover 25 radius :=
  classify.no_strict_cover exclude

end DiskCovering.N25.ClassifiedLower
