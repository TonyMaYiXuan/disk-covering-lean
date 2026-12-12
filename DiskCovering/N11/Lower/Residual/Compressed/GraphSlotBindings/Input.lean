module

public import DiskCovering.Exact.Certificate.FiniteBucketCheck
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotChecks

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.ResidualCompressed11

/-- Buckets preserve the existing evaluation groups of original source slots. -/
def bucket9 : Fin 33 → Fin 12 :=
  (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | 13 => 4 | 14 => 4 | 15 => 4 | 16 => 4 | 17 => 5 | 18 => 5 | 19 => 5 | 20 => 5 | 21 => 6 | 22 => 6 | 23 => 6 | 24 => 6 | 25 => 7 | 26 => 8 | 27 => 9 | 28 => 10 | 29 => 11 | 30 => 11 | 31 => 11 | _ => 11)

def bucket10 : Fin 17 → Fin 5 :=
  (fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 3 | 13 => 3 | 14 => 3 | 15 => 3 | _ => 4)

end DiskCovering.N11.Lower.Residual.Compressed.GraphSlotBindings.ResidualCompressed11
