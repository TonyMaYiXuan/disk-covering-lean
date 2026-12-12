module

public import DiskCovering.N29.Lower.B18.MixedNetwork

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
structure Template where
  weights : Array ℕ
  angles : Array ℕ
  lam : ℕ
  singleCaps : Array ℕ
  doubleCaps : Array ℕ

structure Layout where
  fan : Fin 5
  ears : ℕ
  repeats : ℕ
  template : Fin 120
  rodIndex : Array ℕ
  ownerIndex : Array ℕ
  gapIndex : Array ℕ
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
