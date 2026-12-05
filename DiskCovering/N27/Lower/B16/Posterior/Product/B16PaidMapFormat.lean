module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16PaidMap

structure Map where
  key : Nat
  shift : Fin 16
  reverse : Bool
  centers : Array (Fin 27)
  deriving DecidableEq, Repr

def Map.center (r : Map) (i : Nat) : Fin 27 := r.centers[i]?.getD 0
abbrev Requests := List (Nat × Map)

end DiskCovering.N27.Posterior.Product.B16PaidMap
