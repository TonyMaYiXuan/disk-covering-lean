module

public import DiskCovering.N27.Lower.B16.Posterior.Product.First.Part00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.First.Part00
public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle02
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle02
public import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasNine
meta import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasNine

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First
open Residual.Posterior.Product (Block join)

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.firstContext := join [
  Common000.certified,
  Common001.certified,
  Residual000.certified,
  Residual001.certified
]

def indices : Array Nat := certified.val.toArray
def areaWords := DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea.paid.val.toArray
def lookupAt (i : Fin PhaseClosure.B16WordFarkasNine.family.remaining.size) : Bool :=
  let k := PhaseClosure.B16WordFarkasNine.family.remaining[i.val]
  let pos := address[i.val]?.getD 1650
  if pos<825 then decide (indices[pos]?=some k)
  else decide (areaWords[pos-825]?=some (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 9 k))

theorem frontier_size : PhaseClosure.B16WordFarkasNine.family.remaining.size=825 := by native_decide

def lookup (i : Fin 825) := lookupAt (Fin.cast frontier_size.symm i)

end DiskCovering.N27.Lower.B16.Posterior.Product.First.B16First
end
