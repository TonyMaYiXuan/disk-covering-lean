module

public import DiskCovering.N27.Lower.Posterior.Format
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Kernel

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid

open Residual PhaseClosure PhaseClosure.CompactOrdinaryKernel PhaseClosure.CompactSourcesCodec

abbrev Ref := Nat × Residual.Data

def readRefs (text : String) : Option (List Ref) :=
  parseCompressed (list (pair nat CompactOrdinaryKernel.data)) text

def adequate (e : Posterior.Entry 16) : Bool :=
  match e.2.2 with
  | [p] => decide (p.source=e.2.1 ∧ p.cutRows=0) && PhaseBatchReplay.check p.packed (upperRadiusQ^2)
  | _ => false

def original (r : Posterior.Entry 16) : Ref := (r.1,r.2.1)

def accepted (refs : List Ref) (code : String) : Bool :=
  match Posterior.readBlock 16 code with
  | none => false
  | some rows => decide (rows.map original=refs) && rows.all adequate

end DiskCovering.N27.Posterior.Product.B17Paid
