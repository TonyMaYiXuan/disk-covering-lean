module

public import DiskCovering.N29.Lower.Classification.EightShellPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
/- Same-owner physical source and rational root-cap seed.
ce055a6bf616ececbd5e475075e5d59e2afdacfcef3c0cd48438ee12bdbb1e25  the offline certificate generator
fef6af16eeb41d972cff8f766ec9cddb36c41fac2fea2e0e48fd6eb1630c76fc  the exact certificate input
-/
structure Price where
  gain : ℚ
  cut : ℚ
  full : ℚ
  edge : ℚ
  outer : ℚ
  ends : ℚ
  omitted : ℚ
  deriving Repr

def price (three : Bool) : Price := if three then ⟨893/50,331/50,5,88/25,4091/1000,2411/500,2281/1000⟩ else ⟨161/10,34/5,0,157/50,3043/1000,81/20,0⟩
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
