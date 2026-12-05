module

public import DiskCovering.N27.Lower.B15.Residual.B15TenRelabel
meta import DiskCovering.N27.Lower.B15.Residual.B15TenRelabel
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
meta import DiskCovering.N27.Lower.Classification.ShortPathBounds

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenSpanCheck

open Residual

theorem owner_span_table : ∀ reverse : Bool,∀ base a b : Fin 15,
      ShortPaths.cyclicSpan (B15TenRelabel.owner ⟨reverse,base,false,0⟩ a)
        (B15TenRelabel.owner ⟨reverse,base,false,0⟩ b)=ShortPaths.cyclicSpan a b := by native_decide

end DiskCovering.N27.Classification.B15TenSpanCheck
