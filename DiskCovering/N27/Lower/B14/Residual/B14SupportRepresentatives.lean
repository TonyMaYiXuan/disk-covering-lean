module

public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! The actual ten B14 support words and four folded support cycles.
This generated data is tied to the two case inputs by the source adapter. -/
namespace DiskCovering.N27.Residual.B14SupportCensus

def representatives : Fin 14 → Fin 9 → Fin 14 := ![
  ![0, 1, 2, 3, 4, 6, 8, 10, 12],
  ![0, 1, 2, 3, 5, 6, 8, 10, 12],
  ![0, 1, 2, 3, 5, 7, 8, 10, 12],
  ![0, 1, 2, 4, 5, 6, 8, 10, 12],
  ![0, 1, 2, 4, 5, 7, 8, 10, 12],
  ![0, 1, 2, 4, 5, 7, 9, 10, 12],
  ![0, 1, 2, 4, 5, 7, 9, 11, 12],
  ![0, 1, 2, 4, 6, 7, 8, 10, 12],
  ![0, 1, 2, 4, 6, 7, 9, 10, 12],
  ![0, 1, 3, 4, 6, 7, 9, 10, 12],
  ![0, 1, 3, 2, 4, 6, 8, 10, 12],
  ![0, 1, 3, 5, 4, 6, 8, 10, 12],
  ![0, 1, 3, 5, 7, 6, 8, 10, 12],
  ![0, 1, 3, 5, 7, 8, 6, 4, 2]]

end DiskCovering.N27.Residual.B14SupportCensus
