module

public import DiskCovering.N29.Lower.B18.EarPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank

structure Source where
  rods : Vector ℕ 60
  turnPrice : Vector ℕ 9
  prices : Vector ℕ 3
  localCaps : Vector (Vector (Vector ℕ 9) 2) 3

structure Layout where
  fan : Fin 5
  ears : ℕ
  source : Fin 53
  axis : ℕ
  reversed : Bool
  permutation : Vector (Fin 60) 60

end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
