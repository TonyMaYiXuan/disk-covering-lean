module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding

open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding

/-! A one-pass integer evaluator for the 4,368 by 54 scalar bounds.  The
    mode and index records are read from the materialized input array; no
    rational arithmetic or repeated Finset expansion is used here. -/

def scalarCoefficientFast (b m e : Nat) : Int :=
  let mb := scalarOffset + 165*m
  let r := (intAt mb).toNat
  let p := fastMaskCount (intAt (mb+1)).toNat b
  let q := fastMaskCount (intAt (mb+2)).toNat b
  let table := 2 * (r*36 + p*6 + q)
  intAt (mb+3+3*e) * intAt table +
    intAt (mb+4+3*e) * intAt (table+1) +
    intAt (mb+5+3*e) * 100000000

def scalarBoundFast (e : Nat) : Int := intAt (boundsOffset+e)

def scalarUpperFast (b e : Nat) : Int :=
  let rec loop (m : Nat) (total : Int) : Int :=
    if _hm : m < 67 then
      loop (m+1) (total + scalarCoefficientFast b m e)
    else total
    termination_by 67-m
  loop 0 0

def scalarBoundCheckFast (b e : Nat) : Bool :=
  decide (scalarUpperFast b e ≤ scalarBoundFast e)

def allScalarBoundsCheckFast : Bool :=
  let rec loopB (b : Nat) : Bool :=
    if hb : b < 4368 then
      let rec loopE (e : Nat) : Bool :=
        if he : e < 54 then
          scalarBoundCheckFast b e && loopE (e+1)
        else true
        termination_by 54-e
      loopE 0 && loopB (b+1)
    else true
    termination_by 4368-b
  loopB 0

end DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
