module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounted
public import DiskCovering.N27.Lower.B17.Area17.ChoiceCover
public import DiskCovering.N27.Lower.B17.Area17.StarPhysical

@[expose] public section

namespace DiskCovering.N27.Posterior.Product

open Classification

/-- Every term is named by the corresponding actual-parent exclusion.
The balanced word is used in the nine-shell parent. -/
def omittedWords (k : Nat) : List (List Nat) :=
  Area17.ThinMounted.bank.val ++ Area17.sectorWords false ++
    Area17.Choice.closed ++ (if k = 9 then [Area17.Star.word] else [])

end DiskCovering.N27.Posterior.Product
