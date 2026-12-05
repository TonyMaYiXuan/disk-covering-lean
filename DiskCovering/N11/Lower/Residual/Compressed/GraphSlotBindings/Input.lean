module

public import DiskCovering.Exact.Certificate.FiniteBucketCheck
public import DiskCovering.N11.Lower.Residual.Compressed.GraphSlotChecks

@[expose] public section

namespace DiskCovering.N11.ResidualCompressed11

/-- Buckets preserve the existing evaluation groups of original source slots. -/
def bucket9 : Fin 33 → Fin 12 :=
  ![0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 8, 9, 10, 11, 11, 11, 11]

def bucket10 : Fin 17 → Fin 5 :=
  ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4]

end DiskCovering.N11.ResidualCompressed11
