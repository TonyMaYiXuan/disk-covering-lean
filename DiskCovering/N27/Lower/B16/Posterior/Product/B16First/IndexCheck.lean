module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.IndexData
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.IndexData
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common000
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common001
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Common001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Residual000
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Residual000
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Residual001
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16First.Residual001
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea
meta import DiskCovering.N27.Lower.B16.Posterior.Product.B16FirstArea
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine
meta import DiskCovering.N27.Lower.B16.PhaseClosure.B16WordFarkasNine

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16First

def certified : Block 15 B16Context.firstContext := join [
  DiskCovering.N27.Posterior.Product.B16First.Common000.certified,
  DiskCovering.N27.Posterior.Product.B16First.Common001.certified,
  DiskCovering.N27.Posterior.Product.B16First.Residual000.certified,
  DiskCovering.N27.Posterior.Product.B16First.Residual001.certified
]

def indices : Array Nat := certified.val.toArray
def areaWords := DiskCovering.N27.Posterior.Product.B16FirstArea.paid.val.toArray
def lookupAt (i : Fin DiskCovering.N27.PhaseClosure.B16WordFarkasNine.family.remaining.size) : Bool :=
  let k := DiskCovering.N27.PhaseClosure.B16WordFarkasNine.family.remaining[i.val]
  let pos := address[i.val]?.getD 1650
  if pos<825 then decide (indices[pos]?=some k)
  else decide (areaWords[pos-825]?=some (B16Context.word 9 k))

theorem frontier_size : DiskCovering.N27.PhaseClosure.B16WordFarkasNine.family.remaining.size=825 := by native_decide

def lookup (i : Fin 825) := lookupAt (Fin.cast frontier_size.symm i)

end DiskCovering.N27.Posterior.Product.B16First
