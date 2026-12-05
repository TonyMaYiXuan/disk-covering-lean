module

public import DiskCovering.N16.Lower.Candidate.QuinticData
meta import DiskCovering.N16.Lower.Candidate.QuinticData
public import DiskCovering.N16.Lower.Candidate.QuinticStateChecks
meta import DiskCovering.N16.Lower.Candidate.QuinticStateChecks

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Candidate.QuinticMatrixFastBinding

open DiskCovering.N16.Candidate.QuinticData
open DiskCovering.N16.Candidate.QuinticState
open DiskCovering.FiniteMatrixCertificate

/-! The same integer matrix formula as `QuinticMatrixBinding`, evaluated by
    bounded Array loops.  This is only an execution adapter: the semantic
    formula remains the finite mode sum in `QuinticMatrixBinding`. -/

def fastIndex (b k : Nat) : Nat :=
  (intAt (indexOffset + 5*b + k)).toNat

def fastMaskCount (mask b : Nat) : Nat :=
  let rec loop (k total : Nat) : Nat :=
    if h : k < 5 then
      loop (k+1) (total + if (mask / 2^(fastIndex b k)) % 2 = 1 then 1 else 0)
    else total
    termination_by 5-k
  loop 0 0

def fastFrequency (m d : Nat) : Int :=
  intAt (216 + 18*m + 6 + d)

def fastCoefficient (b m : Nat) : Int :=
  let mb := 216 + 18*m
  let r := (intAt mb).toNat
  let p := fastMaskCount (intAt (mb+1)).toNat b
  let q := fastMaskCount (intAt (mb+2)).toNat b
  let tc := intAt (2 * (r*36 + p*6 + q))
  let ts := intAt (2 * (r*36 + p*6 + q) + 1)
  intAt (mb+3) * tc + intAt (mb+4) * ts - intAt (mb+5) * 100000000

def addMode (b m : Nat) (acc : Array Int) : Array Int :=
  let coefficient := fastCoefficient b m
  let rec loopI (i : Nat) (acc : Array Int) : Array Int :=
    if hi : i < 11 then
      let fi := fastFrequency m (i+1)
      let rec loopJ (j : Nat) (acc : Array Int) : Array Int :=
        if _hj : j < 11 then
          let fj := fastFrequency m (j+1)
          if fi = 0 ∨ fj = 0 then
            loopJ (j+1) acc
          else
            let delta := coefficient * fi * fj
            let ij := i*11+j
            loopJ (j+1) (acc.set! ij (acc[ij]! + delta))
        else acc
        termination_by 11-j
      loopI (i+1) (loopJ 0 acc)
    else acc
    termination_by 11-i
  loopI 0 acc

def fastBlock (b : Nat) : Array Int :=
  let rec loop (m : Nat) (acc : Array Int) : Array Int :=
    if hm : m < 2278 then
      loop (m+1) (addMode b m acc)
    else acc
    termination_by 2278-m
  let acc := loop 0 (Array.replicate 121 0)
  let rec diag (i : Nat) (acc : Array Int) : Array Int :=
    if hi : i < 11 then
      let k := i*11+i
      diag (i+1) (acc.set! k (acc[k]! - 10000000000000))
    else acc
    termination_by 11-i
  diag 0 acc

def fastMatrixWords : Array Int :=
  let rec loop (b : Nat) (acc : Array Int) : Array Int :=
    if hb : b < 4368 then
      let block := fastBlock b
      let rec copy (k : Nat) (acc : Array Int) : Array Int :=
        if hk : k < 121 then
          copy (k+1) (acc.set! (b*121+k) block[k]!)
        else acc
        termination_by 121-k
      loop (b+1) (copy 0 acc)
    else acc
    termination_by 4368-b
  loop 0 (Array.replicate (4368*121) 0)

def matrixWordsBindingCheck : Bool :=
  let words := fastMatrixWords
  allFin (fun p : Fin 4368 × (Fin 11 × Fin 11) =>
    words[p.1.val*121 + (p.2.1.val*11 + p.2.2.val)]! = matrixWord p.1 p.2.1 p.2.2)

end DiskCovering.N16.Candidate.QuinticMatrixFastBinding
