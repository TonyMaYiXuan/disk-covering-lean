module

public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N11.Lower.Classification

abbrev Face := ℕ × ℕ × ℕ
abbrev Edge := ℕ × ℕ

structure CensusState11 where
  boundaryCount : ℕ
  interiorCount : ℕ
  orbit : ℕ
  faces : List Face
  deriving DecidableEq, Repr

structure FarkasRow11 where
  boundaryCount : ℕ
  distances : Array ℕ
  multipliers : Array ℕ
  deriving DecidableEq, Repr

structure CensusCertificate11 where
  rows91 : Array CensusState11
  rows92 : Array CensusState11
  rows101 : Array CensusState11
  farkas91 : Array FarkasRow11
  farkas92 : Array FarkasRow11
  farkas101 : Array FarkasRow11
  deriving DecidableEq, Repr

end DiskCovering.N11.Lower.Classification
