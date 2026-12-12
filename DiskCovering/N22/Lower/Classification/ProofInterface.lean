module

public import DiskCovering.N22.Configuration
public import DiskCovering.Proof.Optimality

@[expose] public section

namespace DiskCovering.N22.Lower.Classification.ProofInterface
open DiskCovering.Proof (NoStrictCover optimalRadius_eq_of_cover_of_no_strict_cover)

/-- `CONFIGURATION` supplies the authoritative radius and these actual centers.
If the centers come from another representation, its agreement with this
radius belongs in the configuration's proof dependencies. -/
def UpperGoal : Prop := covers 22 centers radius
abbrev LowerGoal : Prop := NoStrictCover 22 radius

theorem optimality_of_components (upper : UpperGoal) (lower : LowerGoal) :
    optimalRadius 22 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover upper lower

end DiskCovering.N22.Lower.Classification.ProofInterface
