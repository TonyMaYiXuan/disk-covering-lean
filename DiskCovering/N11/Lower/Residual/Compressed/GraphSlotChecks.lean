module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphInputs

@[expose] public section

namespace DiskCovering.N11.ResidualCompressed11

/-- The exact original source-slot check used by the graph gate. -/
def actualGraphBinding9At (k : Fin 33) : Bool :=
  checkBinding (ResidualGeometry.actualCases ⟨k.val + 4, by omega⟩)
    (DiskCovering.N11.ResidualCompressedGraphInputs11.ordinary9
      (ordinary9Ref k))

def actualGraphBinding10At (k : Fin 17) : Bool :=
  checkBinding (ResidualGeometry.actualCases ⟨k.val + 37, by omega⟩)
    (DiskCovering.N11.ResidualCompressedGraphInputs11.ordinary10 k)

def actualGraphBindingWheel : Bool :=
  checkBinding (ResidualGeometry.actualCases 0)
    DiskCovering.N11.ResidualCompressedData11.wheelGraph

end DiskCovering.N11.ResidualCompressed11
