module

public import DiskCovering.N27.Lower.B14.Area.Group00
public import DiskCovering.N27.Lower.B14.Area.Group01
public import DiskCovering.N27.Lower.B14.Area.Group02

@[expose] public section

namespace DiskCovering.N27.Area.B14

def certified : Block := join [
  DiskCovering.N27.Area.B14.Group00.certified,
  DiskCovering.N27.Area.B14.Group01.certified,
  DiskCovering.N27.Area.B14.Group02.certified
]

theorem excludes (key : Fin 1463) (strip : Bool) (word : List Nat)
    (h : (key.val,strip,word) ∈ certified.val) : Excluded strip word :=
  certified.property _ h

end DiskCovering.N27.Area.B14
