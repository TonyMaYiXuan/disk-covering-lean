module

public import DiskCovering.N27.Lower.B15.Elimination.TenRelabel
meta import DiskCovering.N27.Lower.B15.Elimination.TenRelabel
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
meta import DiskCovering.N27.Lower.Classification.ShortPathBounds

@[expose] public section

namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenSpanCheck

open DiskCovering.N27.Lower.Residual

theorem owner_span_table : ∀ reverse : Bool,∀ base a b : Fin 15,
      DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15TenRelabel.owner ⟨reverse,base,false,0⟩ a)
        (Elimination.Residual.B15TenRelabel.owner ⟨reverse,base,false,0⟩ b)=DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan a b := by native_decide

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenSpanCheck
