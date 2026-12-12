module

public import DiskCovering.N27.Lower.B15.Elimination.SupportRelabel
meta import DiskCovering.N27.Lower.B15.Elimination.SupportRelabel

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets
open scoped BigOperators

def word : Fin 15 → Fin 9 → Fin 4 := ![![1, 1, 1, 2, 2, 2, 2, 2, 2], ![1, 1, 2, 1, 2, 2, 2, 2, 2], ![1, 1, 2, 2, 1, 2, 2, 1, 3], ![1, 1, 2, 2, 1, 2, 2, 2, 2], ![1, 1, 2, 2, 1, 3, 1, 2, 2], ![1, 1, 2, 2, 2, 1, 2, 2, 2], ![1, 2, 1, 2, 1, 2, 1, 2, 3], ![1, 2, 1, 2, 1, 2, 2, 1, 3], ![1, 2, 1, 2, 1, 2, 2, 2, 2], ![1, 2, 1, 2, 2, 1, 2, 1, 3], ![1, 2, 1, 2, 2, 1, 2, 2, 2], ![1, 2, 2, 1, 2, 2, 1, 2, 2], ![0, 2, 1, 2, 2, 2, 2, 2, 2], ![0, 2, 2, 1, 2, 2, 2, 2, 2], ![0, 2, 2, 2, 1, 2, 2, 2, 2]]

def support : Fin 15 → DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Support := ![![0, 1, 2, 3, 5, 7, 9, 11, 13], ![0, 1, 2, 4, 5, 7, 9, 11, 13], ![0, 1, 2, 4, 6, 7, 9, 11, 12], ![0, 1, 2, 4, 6, 7, 9, 11, 13], ![0, 1, 2, 4, 6, 7, 10, 11, 13], ![0, 1, 2, 4, 6, 8, 9, 11, 13], ![0, 1, 3, 4, 6, 7, 9, 10, 12], ![0, 1, 3, 4, 6, 7, 9, 11, 12], ![0, 1, 3, 4, 6, 7, 9, 11, 13], ![0, 1, 3, 4, 6, 8, 9, 11, 12], ![0, 1, 3, 4, 6, 8, 9, 11, 13], ![0, 1, 3, 5, 6, 8, 10, 11, 13], ![0, 0, 2, 3, 5, 7, 9, 11, 13], ![0, 0, 2, 4, 5, 7, 9, 11, 13], ![0, 0, 2, 4, 6, 7, 9, 11, 13]]

theorem support_binding : ∀ i j, (support i j).val=(∑ k : Fin 9, if k.val<j.val then (word i k).val else 0)%15 := by native_decide

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets
