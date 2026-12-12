module

public import DiskCovering.N27.Lower.B16.Elimination.EightRelabel
meta import DiskCovering.N27.Lower.B16.Elimination.EightRelabel

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightTargets
open scoped BigOperators

def word : Fin 6 → Fin 8 → Fin 5 := ![![1, 2, 2, 2, 2, 1, 3, 3], ![1, 2, 2, 2, 2, 2, 2, 3], ![1, 2, 2, 2, 2, 2, 3, 2], ![1, 2, 2, 2, 2, 3, 2, 2], ![1, 2, 2, 2, 3, 2, 2, 2], ![2, 2, 2, 2, 2, 2, 2, 2]]

def support : Fin 6 → DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Support := ![![0, 1, 3, 5, 7, 9, 10, 13], ![0, 1, 3, 5, 7, 9, 11, 13], ![0, 1, 3, 5, 7, 9, 11, 14], ![0, 1, 3, 5, 7, 9, 12, 14], ![0, 1, 3, 5, 7, 10, 12, 14], ![0, 2, 4, 6, 8, 10, 12, 14]]

theorem support_binding : ∀ i j, (support i j).val=(∑ k : Fin 8,if k.val<j.val then (word i k).val else 0)%16 := by native_decide

theorem balanced : ∀ j : Fin 8,support 5 j=⟨2*j.val,by omega⟩ := by native_decide

end DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightTargets
