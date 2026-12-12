module

public import DiskCovering.N27.Lower.B16.Posterior.Product.Second.IndexData
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Second.IndexData
public import DiskCovering.N27.Lower.B16.Posterior.Product.Second.CommonPart00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Second.CommonPart00
public import DiskCovering.N27.Lower.B16.Posterior.Product.Second.CommonPart01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Second.CommonPart01
public import DiskCovering.N27.Lower.B16.Posterior.Product.Second.ResidualPart00
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Second.ResidualPart00
public import DiskCovering.N27.Lower.B16.Posterior.Product.Second.ResidualPart01
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Second.ResidualPart01
public import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle02
meta import DiskCovering.N27.Lower.B16.Posterior.Product.Bundle02
public import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasTen
meta import DiskCovering.N27.Lower.B16.PhaseClosure.WordFarkasTen

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second
open Residual.Posterior.Product (Block join)

def certified : Block 15 DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.secondContext := join [
  Common000.certified,
  Common001.certified,
  Common002.certified,
  Common003.certified,
  Residual000.certified,
  Residual001.certified,
  Residual002.certified,
  Residual003.certified,
  Residual004.certified,
  Residual005.certified,
  Residual006.certified,
  Residual007.certified,
  Residual008.certified,
  Residual009.certified,
  Residual010.certified,
  Residual011.certified,
  Residual012.certified,
  Residual013.certified,
  Residual014.certified,
  Residual015.certified,
  Residual016.certified,
  Residual017.certified,
  Residual018.certified,
  Residual019.certified,
  Residual020.certified,
  Residual021.certified,
  Residual022.certified,
  Residual023.certified,
  Residual024.certified,
  Residual025.certified,
  Residual026.certified,
  Residual027.certified,
  Residual028.certified,
  Residual029.certified,
  Residual030.certified,
  Residual031.certified
]

def indices : Array Nat := certified.val.toArray
def areaWords := DiskCovering.N27.Lower.B16.Posterior.Product.B16SecondArea.paid.val.toArray
/-- Check the same key against the certified product and exact area banks.
The stored positional address can refer to a different key. -/
def coveredKey (keys : Array Nat) (words : Array (List Nat)) (key : Nat) : Bool :=
  keys.contains key || words.contains (DiskCovering.N27.Lower.B16.Posterior.Product.B16Context.word 10 key)

def lookupAt (i : Fin PhaseClosure.B16WordFarkasTen.family.remaining.size) : Bool :=
  coveredKey indices areaWords
    PhaseClosure.B16WordFarkasTen.family.remaining[i.val]

theorem frontier_size : PhaseClosure.B16WordFarkasTen.family.remaining.size=5326 :=
  PhaseClosure.B16WordFarkasTen.frontier_size

def lookup (i : Fin 5326) := lookupAt (Fin.cast frontier_size.symm i)

@[noinline] def checkFrontier (frontier keys : Array Nat)
    (words : Array (List Nat)) : Bool :=
  frontier.all (coveredKey keys words)

/-- Evaluate all of the original frontier keys with one materialization of each bank. -/
def frontierCheck : Bool :=
  checkFrontier PhaseClosure.B16WordFarkasTen.family.remaining indices areaWords

theorem frontier_checked : frontierCheck = true := by native_decide

theorem lookup_checked (i : Fin 5326) : lookup i = true := by
  let j := Fin.cast frontier_size.symm i
  have h := Array.all_eq_true.mp frontier_checked j.val j.isLt
  exact h

end DiskCovering.N27.Lower.B16.Posterior.Product.Second.B16Second
