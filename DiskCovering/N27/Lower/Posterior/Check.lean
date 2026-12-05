module

public import DiskCovering.N27.Lower.Posterior.Format
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Kernel
public import DiskCovering.N27.Lower.PhaseClosure.CompactSources

@[expose] public section

namespace DiskCovering.N27.Posterior

open Residual PhaseClosure PhaseClosure.CompactOrdinaryKernel

def checkedPiece {n : Nat} (p : TypedPacked n) (target : ℚ) : Bool :=
  if n=15 ∨ n=16 then PhaseBatchReplay.check p.packed target else p.packed.check target

def entryCheck {n : Nat} (r : Entry n) : Bool :=
  let bound := match CompactSources.ordinaryData (n+1) r.1 with
    | none => true
    | some d => decide (r.2.1 = d)
  bound && match r.2.2 with
    | [p] => decide (p.source = r.2.1 ∧ p.cutRows = 0) && checkedPiece p (upperRadiusQ^2)
    | [a,b,c,d] => decide (n = 15 ∧ r.1 = 2245) &&
        [a,b,c,d].all (fun p => decide (p.source = r.2.1) && checkedPiece p (upperRadiusQ^2))
    | _ => false

def ordinaryKeys {n : Nat} (rows : List (Entry n)) : List Nat :=
  (rows.filter (fun r => r.2.2.length == 1)).map Prod.fst

def accepts (n : Nat) (code : String) (keys : List Nat) : Bool :=
  match readBlock n code with
  | none => false
  | some rows => decide (ordinaryKeys rows = keys) && rows.all entryCheck

end DiskCovering.N27.Posterior
