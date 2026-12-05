module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.B14.Residual.B14TenRelabel
meta import DiskCovering.N27.Lower.B14.Residual.B14TenRelabel

@[expose] public section

namespace DiskCovering.N27.Residual.B14TenTargets
open scoped BigOperators

def word : Fin 18 → Fin 10 → Fin 3 := ![![0, 2, 1, 1, 2, 1, 2, 1, 2, 2], ![0, 2, 1, 1, 2, 1, 2, 2, 1, 2], ![0, 2, 1, 1, 2, 2, 1, 2, 1, 2], ![0, 2, 1, 2, 1, 1, 2, 1, 2, 2], ![0, 2, 1, 2, 1, 1, 2, 2, 1, 2], ![0, 2, 1, 2, 1, 2, 1, 1, 2, 2], ![0, 2, 1, 2, 1, 2, 1, 2, 1, 2], ![0, 2, 2, 1, 1, 1, 2, 1, 2, 2], ![0, 2, 2, 1, 1, 2, 1, 1, 2, 2], ![1, 1, 1, 1, 2, 1, 2, 1, 2, 2], ![1, 1, 1, 1, 2, 1, 2, 2, 1, 2], ![1, 1, 1, 2, 1, 1, 2, 1, 2, 2], ![1, 1, 1, 2, 1, 1, 2, 2, 1, 2], ![1, 1, 1, 2, 1, 2, 1, 1, 2, 2], ![1, 1, 1, 2, 1, 2, 1, 2, 1, 2], ![1, 1, 2, 1, 1, 2, 1, 1, 2, 2], ![1, 1, 2, 1, 1, 2, 1, 2, 1, 2], ![1, 1, 2, 1, 2, 1, 1, 2, 1, 2]]

def support : Fin 18 → B14TenRelabel.Support := ![![0, 0, 2, 3, 4, 6, 7, 9, 10, 12], ![0, 0, 2, 3, 4, 6, 7, 9, 11, 12], ![0, 0, 2, 3, 4, 6, 8, 9, 11, 12], ![0, 0, 2, 3, 5, 6, 7, 9, 10, 12], ![0, 0, 2, 3, 5, 6, 7, 9, 11, 12], ![0, 0, 2, 3, 5, 6, 8, 9, 10, 12], ![0, 0, 2, 3, 5, 6, 8, 9, 11, 12], ![0, 0, 2, 4, 5, 6, 7, 9, 10, 12], ![0, 0, 2, 4, 5, 6, 8, 9, 10, 12], ![0, 1, 2, 3, 4, 6, 7, 9, 10, 12], ![0, 1, 2, 3, 4, 6, 7, 9, 11, 12], ![0, 1, 2, 3, 5, 6, 7, 9, 10, 12], ![0, 1, 2, 3, 5, 6, 7, 9, 11, 12], ![0, 1, 2, 3, 5, 6, 8, 9, 10, 12], ![0, 1, 2, 3, 5, 6, 8, 9, 11, 12], ![0, 1, 2, 4, 5, 6, 8, 9, 10, 12], ![0, 1, 2, 4, 5, 6, 8, 9, 11, 12], ![0, 1, 2, 4, 5, 7, 8, 9, 11, 12]]

theorem support_binding : ∀ i j, (support i j).val=(∑ k : Fin 10,if k.val<j.val then (word i k).val else 0)%14 := by native_decide

end DiskCovering.N27.Residual.B14TenTargets
