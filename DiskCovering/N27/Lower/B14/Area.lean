module

public import DiskCovering.N27.Lower.B14.Area.Part00
public import DiskCovering.N27.Lower.B14.Area.Part01

@[expose] public section

namespace DiskCovering.N27.Lower.B14.Area
open DiskCovering.N27.Lower.B14.Area.B14Part (Block Excluded join)

def certified : Block := join [
  Block000.certified,
  Block001.certified,
  Block002.certified,
  Block003.certified
]

theorem excludes (key : Fin 1463) (strip : Bool) (word : List Nat)
    (h : (key.val, strip, word) ∈ certified.val) : Excluded strip word :=
  certified.property _ h

end DiskCovering.N27.Lower.B14.Area
