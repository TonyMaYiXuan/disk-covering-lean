module

public import DiskCovering.N29.Lower.Candidate.FlowBlockData
public import Mathlib.Data.Nat.Choose.Basic
public import Std.Data.HashMap.Basic

@[expose] public section

/-! Replay for the first seven colex slots of the degree-six N29 Hessian certificate.
The projected rods are the arithmetic input. No Fourier modes, mixed differences,
or factors of a matrix are inputs to the assembly. -/
namespace DiskCovering.N29.Lower.Candidate.FlowBlock

open DiskCovering.N29.Lower.Candidate.FlowBlockData

def q : Int := 2^64
def dyadic : Int := 2^384
def scale : Int := 10^28

def ceilDiv (a b : Int) : Int := -((-a)/b)

def nearestEven (a b : Int) : Int :=
  let t := a / b
  let twice := 2*(a % b)
  if twice < b then t else if b < twice then t+1 else if t % 2 = 0 then t else t+1

abbrev Box := Int × Int

def timesBox (a b : Box) : Box :=
  let ll := a.1*b.1
  let lh := a.1*b.2
  let hl := a.2*b.1
  let hh := a.2*b.2
  (min (min ll lh) (min hl hh) / dyadic, ceilDiv (max (max ll lh) (max hl hh)) dyadic)

def upperAbs (a : Box) : Int := max (-a.1) a.2

def rounded (a : Box) : Option Int := do
  let u := nearestEven ((a.1+a.2)*10^15) (2*dyadic)
  guard (a.1 ≤ a.2 ∧ (u-1)*dyadic ≤ a.1*10^15 ∧ a.2*10^15 ≤ (u+1)*dyadic)
  return u

structure Rod where
  weight : Int
  c : Int
  response : Array Int
  deriving Inhabited

def readRods : Option (Array Rod) := do
  let ws ← rodWords.decode
  let hs ← responseWords.decode
  guard (ws.size = 106*4 ∧ hs.size = 53*17 ∧ 0 < squaredRadiusNumerator)
  let node := fun (a j : Nat) =>
    if a < 53 then hs.getD (a*17+j) 0 else if a = 53+j then q else 0
  let mut rods := #[]
  let mut total := (0 : Int)
  for e in [:106] do
    let a := ws.getD (e*4) 0
    let b := ws.getD (e*4+1) 0
    let w := ws.getD (e*4+2) 0
    let c := ws.getD (e*4+3) 0
    guard (0 ≤ a ∧ a < 29 ∧ 29 ≤ b ∧ b < 70 ∧ 0 < w ∧ 1430 ≤ c ∧ c ≤ 2000)
    let row := (Array.range 17).map fun j => node a.toNat j - node b.toNat j
    guard (row.foldl (· + ·) 0 = 0)
    rods := rods.push ⟨w,c,row⟩
    total := total + w
  guard (total = q)
  return rods

abbrev Modes := Std.HashMap Nat Int

/-- A signed balanced-base-five key encodes all 17 components, each in [-2,2].
Taking the absolute value folds the two cosine frequencies into the one whose
first nonzero component is positive. The constant mode has zero Hessian. -/
def addMode (m : Modes) (key val : Int) : Modes :=
  if key = 0 then m else m.insert key.natAbs (m.getD key.natAbs 0 + val)

structure PairRow where
  code : Int
  plain : Array Int
  weighted : Array Int

def exactModes (rods : Array Rod) : Modes := Id.run do
  let powers := (Array.range 17).map fun i => (5 : Int)^(16-i)
  let mut modes : Modes := Std.HashMap.emptyWithCapacity 9452
  let mut pairs : Array PairRow := #[]
  for i in [:17] do
    for j in [:17] do
      let x := powers.getD i 0
      let y := powers.getD j 0
      let products := rods.map fun r => r.response.getD i 0 * r.response.getD j 0
      let mut z := (0 : Int)
      for e in [:rods.size] do
        let r := rods.getD e default
        z := z + r.weight * (10000-2*r.c) * products.getD e 0
      modes := addMode modes (x-y) (z*q*squaredRadiusNumerator)
      if i ≤ j then
        let factor : Int := if i = j then 1 else 2
        let a := products.map (fun t => t*factor)
        let weighted := (Array.range rods.size).map fun e =>
          (rods[e]?.map (fun r => r.weight*r.c*a.getD e 0)).getD 0
        pairs := pairs.push ⟨x+y, a, weighted⟩
  for a in pairs do
    for b in pairs do
      if a.code != b.code then
        let mut z := (0 : Int)
        for e in [:rods.size] do
          z := z + a.weighted.getD e 0 * b.plain.getD e 0
        modes := addMode modes (a.code-b.code) z
  return modes

structure Phase where
  sinBox : Box
  cosBox : Box

def readPhases : Option (Std.HashMap Int Phase) := do
  let words ← phaseWords.decode
  guard (words.size % 5 = 0)
  let mut out : Std.HashMap Int Phase := ∅
  for k in [:words.size/5] do
    let w := fun (offset : Nat) => words.getD (5*k+offset) 0
    guard (0 ≤ w 0 ∧ w 0 < 2*10^9 ∧ w 1 ≤ w 2 ∧ w 3 ≤ w 4)
    guard (!out.contains (w 0))
    out := out.insert (w 0) ⟨(w 1,w 2),(w 3,w 4)⟩
  return out

def unpackFrequency (key : Nat) : Option (Array Int) := do
  let mut z : Int := key
  let mut f := #[]
  for _ in [:17] do
    let digit := (z+2)%5-2
    f := f.push digit
    z := (z-digit)/5
  guard (z = 0 ∧ f.foldl (· + ·) 0 = 0)
  return f.reverse

def vertexCode (s span : Int) : Option Nat :=
  if s = span then some 1 else if s = -span then some 7 else if s = 0 then some 0 else none

structure Parts where
  row : Nat
  u : Int
  v : Int
  debit : Int
  code0 : Nat
  code1 : Nat
  deriving Inhabited

def modeParts (frequency : Array Int) (num : Int)
    (phases : Std.HashMap Int Phase) (errors : Array Int) : Option Parts := do
  let mut tail := (0 : Int)
  let mut moment := (0 : Int)
  let mut tails := #[]
  for i in [:17] do
    let u := frequency.getD i 0
    moment := moment+(i : Int)*u
    tail := tail-u
    tails := tails.push tail
  let hi := tails.foldl max 0
  let lo := tails.foldl min 0
  let span := hi-lo
  guard (span = 1 ∨ span = 2)
  let mid := hi+lo
  let key := (71150021*(2*moment-17*mid)+10^9*mid)%(2*10^9)
  let phase ← phases[key]?
  let den := 10000*q^4*squaredRadiusNumerator
  let cbox := (num*dyadic/den, ceilDiv (num*dyadic) den)
  let u ← rounded (timesBox (-cbox.2,-cbox.1) phase.cosBox)
  let v ← rounded (timesBox cbox phase.sinBox)
  let row := span.toNat-1
  let error := ceilDiv (upperAbs phase.cosBox * errors.getD (3*row) 0) dyadic +
    ceilDiv (upperAbs phase.sinBox * errors.getD (3*row+1) 0) dyadic + errors.getD (3*row+2) 0
  let debit := ceilDiv (ceilDiv (upperAbs cbox*error) dyadic * scale) dyadic
  let c0 ← vertexCode (mid-2*tails.getD 0 0) span
  let c1 ← vertexCode (mid-2*tails.getD 1 0) span
  return ⟨row,u,v,debit,c0,c1⟩

def Parts.scalar (a : Parts) (polar : Array Int) (key : Nat) : Int :=
  let t := 2*(43*a.row+key)
  a.u*polar.getD t 0 + a.v*polar.getD (t+1) 0 - a.debit

def modeScalars (frequency : Array Int) (num : Int)
    (phases : Std.HashMap Int Phase) (polar errors : Array Int) : Option (Array Int) := do
  let a ← modeParts frequency num phases errors
  return (Array.range 7).map fun k => a.scalar polar ((6-k)*a.code0+k*a.code1)

/-- Scalar evaluation on (e₀,...,e₀,e₁−e₀,...,e₁−e₀); k is the number
of first differences. Repeated differences are calculated in the signed integers. -/
def mixedScalar (values : Array Int) (k : Nat) : Int :=
  ((List.range (k+1)).map fun j =>
    (-1 : Int)^(k-j) * (Nat.choose k j : Int) * values.getD j 0).sum

/-- Index of the upper triangle entry in the source order (0,0)...(15,15). -/
def upperSlot (i j : Nat) : Nat := i*16-i*(i-1)/2+(j-i)

def reconstruct (differences : Array Int) : Array Int := Id.run do
  let mut out := #[]
  for k in [:7] do
    for i in [:16] do
      for j in [i:16] do
        let index := upperSlot i j
        let mut value := (0 : Int)
        for b in [:k+1] do
          value := value + (Nat.choose k b : Int) * differences.getD (b*136+index) 0
        out := out.push (value - (if i = j then scale / 10000 else 0))
  return out

/-- Mathematical byte-to-matrix interpretation used by the real coefficient theorem. -/
def replay : Option (Array Int) := do
  let rods ← readRods
  let phases ← readPhases
  let polar ← polarWords.decode
  let errors ← errorWords.decode
  guard (polar.size = 2*43*2 ∧ errors.size = 6)
  let modes := exactModes rods
  guard (modes.size = 9452)
  let mut differences : Array Int := Array.replicate (7*136) 0
  for (key,num) in modes.toList do
    let f ← unpackFrequency key
    let scalar ← modeScalars f num phases polar errors
    let support := (Array.range 16).filter fun i => f.getD (i+1) 0 != 0
    for k in [:7] do
      let diff := mixedScalar scalar k
      if diff != 0 then
        for i in support do
          for j in support do
            if i ≤ j then
              let term := diff * f.getD (i+1) 0 * f.getD (j+1) 0
              differences := differences.modify (136*k + upperSlot i j) (· + term)
  return reconstruct differences

/-- The same conservative integer Schur recurrence and diagonal debit as the
source verifier, with all intermediate pivots retained for comparison. -/
def integerPivots (rows : Array Int) : Option (Array Int) := do
  guard (rows.size = 7*136)
  let mut result := #[]
  for r in [:7] do
    let mut a := rows.extract (r*136) ((r+1)*136)
    for k in [:16] do
      let p := a.getD (upperSlot k k) 0
      guard (0 < p)
      result := result.push p
      for i in [k+1:16] do
        let edge := a.getD (upperSlot k i) 0
        for j in [i:16] do
          let drop := edge*a.getD (upperSlot k j) 0/p
          a := a.modify (upperSlot i j) (· - drop)
        a := a.modify (upperSlot i i) (· - ((15-k : Nat) : Int))
  return result

/-- Public access to the very same hash-table entries consumed by the colex
replay. Slot zero represents the constant frequency, whose Hessian vanishes. -/
def groupedIntegerRows : Array (Nat × Int) :=
  #[(0,0)] ++ ((readRods.map exactModes).getD ∅).toList.toArray

def groupedVector (key : Nat) : Array Int := (unpackFrequency key).getD #[]

def groupedFrequency (key : Nat) (i : Fin 17) : Int := (groupedVector key).getD i.val 0

/-- The very same rounded coefficients and remainder debit that feed replay. -/
def groupedParts (key : Nat) (num : Int) : Option Parts := do
  let f ← unpackFrequency key
  let p ← readPhases
  let err ← errorWords.decode
  modeParts f num p err

end DiskCovering.N29.Lower.Candidate.FlowBlock
