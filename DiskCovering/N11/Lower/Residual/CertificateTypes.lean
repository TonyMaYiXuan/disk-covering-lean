module

public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.ResidualCert

inductive DomainNode11 where
  | split (axis left right : Nat)
  | empty
  | leaf
  deriving DecidableEq, Repr

inductive BoundNode11 where
  | split (axis left right : Nat)
  | empty
  | row (row : Nat)
  | mix (numerators : Array Nat) (denominator : Nat)
  deriving DecidableEq, Repr

structure Stress11 where
  weightNumerators : Array Nat
  downwardNumerators : Array Nat
  deriving DecidableEq, Repr

structure RefinedRoot11 where
  oldLeaf : Nat
  nodes : Array BoundNode11
  deriving DecidableEq, Repr

structure OrdinaryCertificate11 where
  entryIndex : Nat
  boundaryCount : Nat
  interiorCount : Nat
  orbit : Nat
  faces : Array (Nat × Nat × Nat)
  pairs : Array (Nat × Nat)
  weightBits : Nat
  conductanceBits : Nat
  mixBits : Nat
  stresses : Array Stress11
  oldForest : Array DomainNode11
  roots : Array RefinedRoot11
  deriving DecidableEq, Repr

structure ResidualCertificate11 where
  entries : Array OrdinaryCertificate11
  deriving DecidableEq, Repr

end DiskCovering.N11.Lower.Residual.ResidualCert
