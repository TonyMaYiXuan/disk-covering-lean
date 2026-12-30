module

@[expose] public section

/-!
Pure `Init`-only computational kernels for N27 finite certificate checkers.
Placed in its own precompiled `[[lean_lib]]` (`N27Native`) with zero
`DiskCovering` or `Mathlib` dependencies so Lake compiles only this module
to a native shared library across macOS, Linux, and Windows.

All arithmetic is exact (`Nat`, `Int`, `Rat`, `UInt32`); no floating-point
operations or unsafe primitives are used. Every loop is written as a plain
tail-recursive function so that both C code generation and consumer
equivalence proofs stay direct and transparent.
-/

namespace DiskCovering.N27.Lower.NativeKernel

/-! ## Section 0: Exact `Init` rational and interval primitives -/

@[inline] def rle (a b : Rat) : Bool := !Rat.blt b a
@[inline] def rlt (a b : Rat) : Bool := Rat.blt a b
@[inline] def rmin (a b : Rat) : Rat := if !Rat.blt b a then a else b
@[inline] def rmax (a b : Rat) : Rat := if !Rat.blt b a then b else a
@[inline] def rabs (a : Rat) : Rat := if Rat.blt a 0 then Rat.neg a else a
@[inline] def rnat (n : Nat) : Rat := Rat.ofInt (Int.ofNat n)

def rpow (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => Rat.mul (rpow a n) a

structure RBounds where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr, Inhabited

@[inline] def rbPoint (q : Rat) : RBounds := ⟨q, q⟩
@[inline] def rbAdd (a b : RBounds) : RBounds := ⟨Rat.add a.lo b.lo, Rat.add a.hi b.hi⟩
@[inline] def rbNeg (a : RBounds) : RBounds := ⟨Rat.neg a.hi, Rat.neg a.lo⟩
@[inline] def rbSub (a b : RBounds) : RBounds := rbAdd a (rbNeg b)

@[inline] def rbMul (a b : RBounds) : RBounds :=
  let p00 := Rat.mul a.lo b.lo
  let p01 := Rat.mul a.lo b.hi
  let p10 := Rat.mul a.hi b.lo
  let p11 := Rat.mul a.hi b.hi
  ⟨rmin (rmin p00 p01) (rmin p10 p11), rmax (rmax p00 p01) (rmax p10 p11)⟩

@[inline] def rbScale (a : RBounds) (q : Rat) : RBounds := rbMul a (rbPoint q)
@[inline] def rbPow (a : RBounds) (n : Nat) : RBounds := ⟨rpow a.lo n, rpow a.hi n⟩
@[inline] def rbAbsUpper (a : RBounds) : Rat := rmax (rabs a.lo) (rabs a.hi)
@[inline] def rbPosInv (a : RBounds) : RBounds := ⟨Rat.inv a.hi, Rat.inv a.lo⟩

@[inline] def rbMid (a : RBounds) : Rat := Rat.div (Rat.add a.lo a.hi) (rnat 2)
@[inline] def rbLeft (a : RBounds) : RBounds := ⟨a.lo, rbMid a⟩
@[inline] def rbRight (a : RBounds) : RBounds := ⟨rbMid a, a.hi⟩

def rbEnclose (coeffs : List RBounds) (x : RBounds) : RBounds :=
  coeffs.foldr (fun c rest => rbAdd c (rbMul x rest)) (rbPoint 0)

/-! ## Section 1: B15 support census kernel (`B15SupportChecks`) -/

structure B15Source where
  valid : Bool
  anchorRods : Array (Nat × Nat)
  faceRods : Array (Nat × Nat)
  activeFaces : Array Nat
  deriving Inhabited

inductive B15Case where
  | gap
  | source (id : Nat) (oRev : Bool) (oBase : Nat) (sRev : Bool) (sBase : Nat)
      (centers : Array Nat) (images : Array Nat)
  | survivor (id : Nat) (oRev : Bool) (oBase : Nat) (sRev : Bool) (sBase : Nat)
  deriving Inhabited

structure B15Table where
  cases : Array B15Case
  codes : Array Nat
  orbits : Array Nat
  deriving Inhabited

@[inline] def b15StepVal (d : Nat) : Nat :=
  match d with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 12
  | 5 => 13
  | _ => 14

@[inline] def b15AddMod15 (a b : Nat) : Nat :=
  let s := a + b
  if s >= 15 then s - 15 else s

@[inline] def b15Span15 (a b : Nat) : Nat :=
  let d := if a >= b then a - b else b - a
  if d <= 15 - d then d else 15 - d

@[inline] def b15Bit32 (k : Nat) : UInt32 :=
  (1 : UInt32) <<< k.toUInt32

@[inline] def b15HasBit32 (m : UInt32) (k : Nat) : Bool :=
  ((m >>> k.toUInt32) &&& (1 : UInt32)) != (0 : UInt32)

def b15Pop4 : Array Nat := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]

@[inline] def b15Popcount15 (m : UInt32) : Nat :=
  let n := m.toNat
  b15Pop4[n &&& 15]! + b15Pop4[(n >>> 4) &&& 15]! +
  b15Pop4[(n >>> 8) &&& 15]! + b15Pop4[(n >>> 12) &&& 7]!

@[inline] def b15HitsEverySix (mask : UInt32) : Bool :=
  let m30 : UInt32 := mask ||| (mask <<< (15 : UInt32))
  ((m30 &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (1 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (2 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (3 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (4 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (5 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (6 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (7 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (8 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (9 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (10 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (11 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (12 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (13 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32)) &&
  (((m30 >>> (14 : UInt32)) &&& (0x7E : UInt32)) != (0 : UInt32))

def b15SearchAux (codes : Array Nat) (code : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if codes[mid]! < code then b15SearchAux codes code fuel (mid + 1) hi
      else b15SearchAux codes code fuel lo mid
    else lo

@[inline] def b15Owner (rev : Bool) (base i : Nat) : Nat :=
  (if rev then base + 15 - i else base + i) % 15

@[inline] def b15Shell (rev : Bool) (base i : Nat) : Nat :=
  (if rev then base + 9 - i else base + i) % 9

@[inline] def b15Edge (rev : Bool) (base i : Nat) : Nat :=
  if rev then b15Shell true base ((i + 1) % 9) else b15Shell false base i

@[inline] def b15Anchor (rev : Bool) (base i : Nat) : Nat :=
  if rev then b15Owner true base ((i + 1) % 15) else b15Owner false base i

@[inline] def b15Center (oRev : Bool) (oBase : Nat) (sRev : Bool) (sBase : Nat) (v : Nat) : Nat :=
  if v < 15 then b15Owner oRev oBase v
  else 15 + b15Shell sRev sBase (v - 15)

def b15AddTri (adj : Array UInt32) (c0 c1 c2 : Nat) : Array UInt32 :=
  let tri := b15Bit32 c0 ||| b15Bit32 c1 ||| b15Bit32 c2
  let adj := adj.set! c0 (adj[c0]! ||| tri)
  let adj := adj.set! c1 (adj[c1]! ||| tri)
  adj.set! c2 (adj[c2]! ||| tri)

/-- Reflexive adjacency bitmask for the 15-owner cycle plus isolated shell vertices 15..23. -/
def b15OwnerCycleBase : Array UInt32 := #[
  0x004003, 0x000007, 0x00000E, 0x00001C, 0x000038,
  0x000070, 0x0000E0, 0x0001C0, 0x000380, 0x000700,
  0x000E00, 0x001C00, 0x003800, 0x007000, 0x006001,
  0x008000, 0x010000, 0x020000, 0x040000, 0x080000,
  0x100000, 0x200000, 0x400000, 0x800000
]

def b15BuildAdj (u0 u1 u2 u3 u4 u5 u6 u7 u8 : Nat) : Array UInt32 :=
  let adj := b15OwnerCycleBase
  let adj := b15AddTri adj 16 15 u0
  let adj := b15AddTri adj 17 16 u1
  let adj := b15AddTri adj 18 17 u2
  let adj := b15AddTri adj 19 18 u3
  let adj := b15AddTri adj 20 19 u4
  let adj := b15AddTri adj 21 20 u5
  let adj := b15AddTri adj 22 21 u6
  let adj := b15AddTri adj 23 22 u7
  b15AddTri adj 15 23 u8

def b15CheckAnchorsAux (rods : Array (Nat × Nat))
    (oRev0 : Bool) (oBase0 : Nat) (sRev0 : Bool) (sBase0 : Nat)
    (oRevC : Bool) (oBaseC : Nat) (centers : Array Nat) (k : Nat) : Bool :=
  if h : k < rods.size then
    let (i, v) := rods[k]
    if i < 15 then
      let a0 := b15Anchor oRevC oBaseC i
      let a1 := if a0 + 1 == 15 then 0 else a0 + 1
      let cv := if v < 24 then b15Center oRev0 oBase0 sRev0 sBase0 (centers[v]!) else 0
      if cv == a0 || cv == a1 then
        b15CheckAnchorsAux rods oRev0 oBase0 sRev0 sBase0 oRevC oBaseC centers (k + 1)
      else false
    else false
  else true
termination_by rods.size - k

def b15CheckFaceRodsAux (rods : Array (Nat × Nat))
    (oRev0 : Bool) (oBase0 : Nat) (sRev0 : Bool) (sBase0 : Nat)
    (centers images : Array Nat) (k : Nat) : Bool :=
  if h : k < rods.size then
    let (f, v) := rods[k]
    let cv := if v < 24 then b15Center oRev0 oBase0 sRev0 sBase0 (centers[v]!) else 0
    let ok :=
      if f < 9 then
        let base := f * 3
        let im0 := b15Center oRev0 oBase0 sRev0 sBase0 (images[base]!)
        let im1 := b15Center oRev0 oBase0 sRev0 sBase0 (images[base + 1]!)
        let im2 := b15Center oRev0 oBase0 sRev0 sBase0 (images[base + 2]!)
        cv == im0 || cv == im1 || cv == im2
      else cv == 0
    if ok then
      b15CheckFaceRodsAux rods oRev0 oBase0 sRev0 sBase0 centers images (k + 1)
    else false
  else true
termination_by rods.size - k

def b15CheckActiveFacesAux (faces : Array Nat) (adj : Array UInt32)
    (oRev0 : Bool) (oBase0 : Nat) (sRev0 : Bool) (sBase0 : Nat)
    (images : Array Nat) (k : Nat) : Bool :=
  if h : k < faces.size then
    let f := faces[k]
    let ok :=
      if f < 9 then
        let base := f * 3
        let im0 := b15Center oRev0 oBase0 sRev0 sBase0 (images[base]!)
        let im1 := b15Center oRev0 oBase0 sRev0 sBase0 (images[base + 1]!)
        let im2 := b15Center oRev0 oBase0 sRev0 sBase0 (images[base + 2]!)
        b15HasBit32 (adj[im0]!) im1 &&
        b15HasBit32 (adj[im0]!) im2 &&
        b15HasBit32 (adj[im1]!) im2
      else true
    if ok then
      b15CheckActiveFacesAux faces adj oRev0 oBase0 sRev0 sBase0 images (k + 1)
    else false
  else true
termination_by faces.size - k

def b15CheckSource (src : B15Source)
    (oRev0 : Bool) (oBase0 : Nat) (sRev0 : Bool) (sBase0 : Nat)
    (oRevS : Bool) (oBaseS : Nat) (centers images : Array Nat)
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 : Nat) : Bool :=
  if !src.valid then false
  else
    let oRevC := oRev0 != oRevS
    let oBaseC := b15Owner oRev0 oBase0 oBaseS
    if !b15CheckAnchorsAux src.anchorRods oRev0 oBase0 sRev0 sBase0 oRevC oBaseC centers 0 then false
    else if !b15CheckFaceRodsAux src.faceRods oRev0 oBase0 sRev0 sBase0 centers images 0 then false
    else
      let adj := b15BuildAdj u0 u1 u2 u3 u4 u5 u6 u7 u8
      b15CheckActiveFacesAux src.activeFaces adj oRev0 oBase0 sRev0 sBase0 images 0

@[inline] def b15GetU (u0 u1 u2 u3 u4 u5 u6 u7 u8 j : Nat) : Nat :=
  match j with
  | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4
  | 5 => u5 | 6 => u6 | 7 => u7 | _ => u8

def b15CheckSurvivorAux (target : Array Nat)
    (oRevC : Bool) (oBaseC : Nat) (sRevC : Bool) (sBaseC : Nat)
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 : Nat) (j : Nat) : Bool :=
  if j < 9 then
    let ej := b15Edge sRevC sBaseC j
    if b15GetU u0 u1 u2 u3 u4 u5 u6 u7 u8 ej == b15Owner oRevC oBaseC (target[j]!) then
      b15CheckSurvivorAux target oRevC oBaseC sRevC sBaseC u0 u1 u2 u3 u4 u5 u6 u7 u8 (j + 1)
    else false
  else true
termination_by 9 - j

def b15CheckSurvivor (targets : Array (Array Nat)) (id : Nat)
    (oRev0 : Bool) (oBase0 : Nat) (sRev0 : Bool) (sBase0 : Nat)
    (oRevS : Bool) (oBaseS : Nat) (sRevS : Bool) (sBaseS : Nat)
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 : Nat) : Bool :=
  let oRevC := oRev0 != oRevS
  let oBaseC := b15Owner oRev0 oBase0 oBaseS
  let sRevC := sRev0 != sRevS
  let sBaseC := b15Shell sRev0 sBase0 sBaseS
  b15CheckSurvivorAux (targets[id]!) oRevC oBaseC sRevC sBaseC u0 u1 u2 u3 u4 u5 u6 u7 u8 0

def b15CheckCode (t : B15Table) (sources : Array B15Source) (targets : Array (Array Nat))
    (code : Nat) : Bool :=
  let u0 := 0
  let d0 := code % 7; let q1 := code / 7
  let u1 := b15AddMod15 u0 (b15StepVal d0)
  let d1 := q1 % 7; let q2 := q1 / 7
  let u2 := b15AddMod15 u1 (b15StepVal d1)
  let d2 := q2 % 7; let q3 := q2 / 7
  let u3 := b15AddMod15 u2 (b15StepVal d2)
  let d3 := q3 % 7; let q4 := q3 / 7
  let u4 := b15AddMod15 u3 (b15StepVal d3)
  let d4 := q4 % 7; let q5 := q4 / 7
  let u5 := b15AddMod15 u4 (b15StepVal d4)
  let d5 := q5 % 7; let q6 := q5 / 7
  let u6 := b15AddMod15 u5 (b15StepVal d5)
  let d6 := q6 % 7; let q7 := q6 / 7
  let u7 := b15AddMod15 u6 (b15StepVal d6)
  let d7 := q7 % 7
  let u8 := b15AddMod15 u7 (b15StepVal d7)
  if !(b15Span15 u8 u0 <= 3) then true
  else
    let mask : UInt32 :=
      b15Bit32 u0 ||| b15Bit32 u1 ||| b15Bit32 u2 |||
      b15Bit32 u3 ||| b15Bit32 u4 ||| b15Bit32 u5 |||
      b15Bit32 u6 ||| b15Bit32 u7 ||| b15Bit32 u8
    if b15Popcount15 mask < 8 then true
    else if !(b15Span15 u0 u2 <= 5 && b15Span15 u1 u3 <= 5 && b15Span15 u2 u4 <= 5 &&
              b15Span15 u3 u5 <= 5 && b15Span15 u4 u6 <= 5 && b15Span15 u5 u7 <= 5 &&
              b15Span15 u6 u8 <= 5 && b15Span15 u7 u0 <= 5 && b15Span15 u8 u1 <= 5) then true
    else if !b15HitsEverySix mask then true
    else
      let row := b15SearchAux t.codes code 20 0 t.codes.size
      if hrow : row < t.orbits.size then
        let packed := t.orbits[row]
        if packed < 1979 * 540 then
          let oRev0 := (packed / 270) % 2 == 1
          let oBase0 := (packed / 18) % 15
          let sRev0 := (packed / 9) % 2 == 1
          let sBase0 := packed % 9
          match t.cases[packed / 540]! with
          | .gap => false
          | .source id oRevS oBaseS _ _ centers images =>
            b15CheckSource (sources[id]!) oRev0 oBase0 sRev0 sBase0 oRevS oBaseS
              centers images u0 u1 u2 u3 u4 u5 u6 u7 u8
          | .survivor id oRevS oBaseS sRevS sBaseS =>
            b15CheckSurvivor targets id oRev0 oBase0 sRev0 sBase0 oRevS oBaseS sRevS sBaseS
              u0 u1 u2 u3 u4 u5 u6 u7 u8
        else false
      else false

def b15BlockLoop (t : B15Table) (sources : Array B15Source) (targets : Array (Array Nat))
    (baseCode : Nat) (offset : Nat) : Bool :=
  if offset < 117649 then
    if b15CheckCode t sources targets (baseCode + offset) then
      b15BlockLoop t sources targets baseCode (offset + 1)
    else false
  else true
termination_by 117649 - offset

def b15BlockCheck (t : B15Table) (sources : Array B15Source) (targets : Array (Array Nat))
    (part : Nat) : Bool :=
  b15BlockLoop t sources targets (part * 117649) 0

/-! ## Section 2: Compact sources codec (`CompactSourcesCodec`) -/

@[inline] def codecDigitByte (b : UInt8) : Option Nat :=
  if 65 <= b && b <= 90 then some (b.toNat - 65)
  else if 97 <= b && b <= 122 then some (b.toNat - 97 + 26)
  else if 48 <= b && b <= 57 then some (b.toNat - 48 + 52)
  else if b == 45 then some 62
  else if b == 95 then some 63
  else none

def codecDecodeBytes (bytes : ByteArray) (pos value shift : Nat) (out : Array Nat) :
    Option (Array Nat) :=
  if pos < bytes.size then
    match codecDigitByte (bytes.get! pos) with
    | none => none
    | some d =>
        if d < 32 then
          if shift == 0 || 0 < d then
            codecDecodeBytes bytes (pos + 1) 0 0 (out.push (value + (d <<< shift)))
          else none
        else
          codecDecodeBytes bytes (pos + 1) (value + ((d - 32) <<< shift)) (shift + 5) out
  else if shift == 0 then some out else none
termination_by bytes.size - pos

def codecAppendCopy (distance : Nat) : Nat → Array Nat → Option (Array Nat)
  | 0, words => some words
  | count + 1, words => do
      let value ← words[words.size - distance]?
      codecAppendCopy distance count (words.push value)

/-! ## Section 3: Exact rational Taylor trig & circle-cap checkers -/

def piApprox : Rat := Rat.divInt 3141592653589793238465 1000000000000000000000
def radianError : Rat := Rat.divInt 1 1000000000000000000000
def radErrDen : Nat := 1000000000000000000000
def turnErrDen1 : Rat := rnat 100000000000000000000
def turnErrConst : Rat := Rat.divInt 1 1000000000000000000000

def cosTaylorHorner (p2 : Int) (q2 : Nat) : Nat → Int → Nat → Int × Nat
  | 0, num, den => (num, den)
  | k + 1, num, den =>
      let m := (2 * k + 1) * (2 * k + 2) * q2
      let den' := den * m
      let num' := (den' : Int) - p2 * num
      cosTaylorHorner p2 q2 k num' den'

def sinTaylorHorner (p2 : Int) (q2 : Nat) : Nat → Int → Nat → Int × Nat
  | 0, num, den => (num, den)
  | k + 1, num, den =>
      let m := (2 * k + 2) * (2 * k + 3) * q2
      let den' := den * m
      let num' := (den' : Int) - p2 * num
      sinTaylorHorner p2 q2 k num' den'

def cosTaylorFrac (p : Int) (q : Nat) : Int × Nat :=
  cosTaylorHorner (p * p) (q * q) 24 1 1

def sinTaylorFrac (p : Int) (q : Nat) : Int × Nat :=
  let (num, den) := sinTaylorHorner (p * p) (q * q) 24 1 1
  (num * p, den * q)

@[inline] def fracLeRat (num : Int) (den : Nat) (r : Rat) : Bool :=
  decide (num * (r.den : Int) ≤ r.num * (den : Int))

@[inline] def ratLeFrac (r : Rat) (num : Int) (den : Nat) : Bool :=
  decide (r.num * (den : Int) ≤ num * (r.den : Int))

def checkSinRadian (x lo hi : Rat) : Bool :=
  if rle (rabs x) (rnat 7) then
    let (cn, cd) := sinTaylorFrac x.num x.den
    let cE : Int := cn * (radErrDen : Int)
    let dE : Nat := cd * radErrDen
    ratLeFrac lo (cE - (cd : Int)) dE && fracLeRat (cE + (cd : Int)) dE hi
  else false

def checkCosRadian (x lo hi : Rat) : Bool :=
  if rle (rabs x) (rnat 7) then
    let (cn, cd) := cosTaylorFrac x.num x.den
    let cE : Int := cn * (radErrDen : Int)
    let dE : Nat := cd * radErrDen
    ratLeFrac lo (cE - (cd : Int)) dE && fracLeRat (cE + (cd : Int)) dE hi
  else false

def checkSinTurn (u lo hi : Rat) : Bool :=
  if rle 0 u && rle u 1 then
    let x := Rat.mul (Rat.mul (rnat 2) piApprox) u
    let (cn, cd) := sinTaylorFrac x.num x.den
    let eNum : Int := (10 : Int) * u.num + (u.den : Int)
    let eDen : Nat := radErrDen * u.den
    let cE : Int := cn * (eDen : Int)
    let cdE : Int := (cd : Int) * eNum
    let dE : Nat := cd * eDen
    ratLeFrac lo (cE - cdE) dE && fracLeRat (cE + cdE) dE hi
  else false

def checkCosTurn (u lo hi : Rat) : Bool :=
  if rle 0 u && rle u 1 then
    let x := Rat.mul (Rat.mul (rnat 2) piApprox) u
    let (cn, cd) := cosTaylorFrac x.num x.den
    let eNum : Int := (10 : Int) * u.num + (u.den : Int)
    let eDen : Nat := radErrDen * u.den
    let cE : Int := cn * (eDen : Int)
    let cdE : Int := (cd : Int) * eNum
    let dE : Nat := cd * eDen
    ratLeFrac lo (cE - cdE) dE && fracLeRat (cE + cdE) dE hi
  else false

def threeHalves : Rat := Rat.divInt 3 2

def acosCheck (lower angle : Rat) : Bool :=
  if rle 1 lower then rle 0 angle
  else rle 0 angle && rle angle threeHalves && checkCosRadian angle (-1) lower

def asinCheck (upper angle : Rat) : Bool :=
  rle 0 angle && rle angle threeHalves && checkSinRadian angle upper 1

def quadMinNonnegFrac (radius : Rat) (qn : Int) (qd : Nat) (lo hi : Rat) : Bool :=
  let rqN : Int := radius.num * qn
  let rqD : Nat := radius.den * qd
  if decide (rqN * (lo.den : Int) ≤ lo.num * (rqD : Int)) then
    let base := Rat.add (Rat.mul lo lo) (Rat.sub (Rat.mul radius radius) 1)
    decide ((2 : Int) * rqN * lo.num * (base.den : Int) ≤
      base.num * ((rqD * lo.den : Nat) : Int))
  else if decide (hi.num * (rqD : Int) ≤ rqN * (hi.den : Int)) then
    let base := Rat.add (Rat.mul hi hi) (Rat.sub (Rat.mul radius radius) 1)
    decide ((2 : Int) * rqN * hi.num * (base.den : Int) ≤
      base.num * ((rqD * hi.den : Nat) : Int))
  else
    let r2m1 := Rat.sub (Rat.mul radius radius) 1
    decide (rqN * rqN * (r2m1.den : Int) ≤ r2m1.num * ((rqD * rqD : Nat) : Int))

def quadCircleCapCheck (radius : Rat) (box : RBounds) (angle : Rat) : Bool :=
  if rlt 0 radius && rlt 0 box.lo && rle box.lo box.hi &&
      rle 0 angle && rle angle threeHalves && rle (rabs angle) (rnat 7) then
    let (cn, cd) := cosTaylorFrac angle.num angle.den
    let cE : Int := cn * (radErrDen : Int)
    let dE : Nat := cd * radErrDen
    decide (-(dE : Int) ≤ cE - (cd : Int)) &&
    quadMinNonnegFrac radius (cE + (cd : Int)) dE box.lo box.hi
  else false

/-! ## Section 4: Seventh-order Bernstein checker (`BernsteinSeven`) -/

def chooseTable : Array (Array Rat) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 0, 0, 0, 0, 0, 0],
  #[1, 2, 1, 0, 0, 0, 0, 0],
  #[1, 3, 3, 1, 0, 0, 0, 0],
  #[1, 4, 6, 4, 1, 0, 0, 0],
  #[1, 5, 10, 10, 5, 1, 0, 0],
  #[1, 6, 15, 20, 15, 6, 1, 0],
  #[1, 7, 21, 35, 35, 21, 7, 1]
]

def choose7 : Array Rat := #[1, 7, 21, 35, 35, 21, 7, 1]

def bernsteinPowerC : Array Rat := #[
  1, 0, Rat.divInt (-1) 12, 0, Rat.divInt 1 360, 0, Rat.divInt (-1) 20160, 0
]

def bernsteinPowerS : Array Rat := #[
  0, Rat.divInt (-1) 3, 0, Rat.divInt 1 60, 0, Rat.divInt (-1) 2520, 0, Rat.divInt 1 181440
]

def buildPows8 (x : Rat) : Array Rat :=
  let x2 := Rat.mul x x
  let x3 := Rat.mul x2 x
  let x4 := Rat.mul x3 x
  let x5 := Rat.mul x4 x
  let x6 := Rat.mul x5 x
  let x7 := Rat.mul x6 x
  #[1, x, x2, x3, x4, x5, x6, x7]

def bernsteinShiftedLoop (powTable aPows dPows : Array Rat) (k l : Nat) (acc : Rat) : Rat :=
  if l < 8 then
    let pl := powTable[l]!
    let acc' :=
      if pl == 0 then acc
      else
        let c := (chooseTable[l]!)[k]!
        Rat.add acc (Rat.mul (Rat.mul (Rat.mul pl c) (aPows[l - k]!)) (dPows[k]!))
    bernsteinShiftedLoop powTable aPows dPows k (l + 1) acc'
  else acc
termination_by 8 - l

def bernsteinCoeffLoop (spC spS row : Array Rat) (j k : Nat) (accC accS : Rat) : Rat × Rat :=
  if k <= j then
    let w := Rat.div (row[k]!) (choose7[k]!)
    bernsteinCoeffLoop spC spS row j (k + 1)
      (Rat.add accC (Rat.mul (spC[k]!) w))
      (Rat.add accS (Rat.mul (spS[k]!) w))
  else (accC, accS)
termination_by j + 1 - k

def bernsteinBuildSp (aPows dPows : Array Rat) (k : Nat) (spC spS : Array Rat) :
    Array Rat × Array Rat :=
  if k < 8 then
    bernsteinBuildSp aPows dPows (k + 1)
      (spC.push (bernsteinShiftedLoop bernsteinPowerC aPows dPows k k 0))
      (spS.push (bernsteinShiftedLoop bernsteinPowerS aPows dPows k k 0))
  else (spC, spS)
termination_by 8 - k

def bernsteinCheckJLoop (cosine sine : RBounds) (thr : Rat) (spC spS : Array Rat) (j : Nat) : Bool :=
  if j < 8 then
    let (coeffC, coeffS) := bernsteinCoeffLoop spC spS (chooseTable[j]!) j 0 0 0
    let c0 := Rat.mul cosine.lo coeffC
    let c1 := Rat.mul cosine.hi coeffC
    let s0 := Rat.mul sine.lo coeffS
    let s1 := Rat.mul sine.hi coeffS
    if rle thr (Rat.add c0 s0) && rle thr (Rat.add c0 s1) &&
       rle thr (Rat.add c1 s0) && rle thr (Rat.add c1 s1) then
      bernsteinCheckJLoop cosine sine thr spC spS (j + 1)
    else false
  else true
termination_by 8 - j

def bernsteinCheckPiece (cosine sine : RBounds) (thr a b : Rat) : Bool :=
  let aPows := buildPows8 a
  let dPows := buildPows8 (Rat.sub b a)
  let (spC, spS) := bernsteinBuildSp aPows dPows 0 (Array.mkEmpty 8) (Array.mkEmpty 8)
  bernsteinCheckJLoop cosine sine thr spC spS 0

def bernsteinSideLoop (cosine sine : RBounds) (thr lo hi : Rat) (i : Nat) : Bool :=
  if i < 16 then
    let r16 := rnat 16
    let d := Rat.sub hi lo
    let a := Rat.add lo (Rat.div (Rat.mul d (rnat i)) r16)
    let b := Rat.add lo (Rat.div (Rat.mul d (rnat (i + 1))) r16)
    if bernsteinCheckPiece cosine sine thr a b then
      bernsteinSideLoop cosine sine thr lo hi (i + 1)
    else false
  else true
termination_by 16 - i

def bernsteinSevenCheck (cosine sine shift : RBounds) (m : Rat) : Bool :=
  if !(rle shift.lo 0 && rle 0 shift.hi) then false
  else
    let w := rmax (Rat.neg shift.lo) shift.hi
    let w2 := Rat.mul w w
    let w4 := Rat.mul w2 w2
    let w8 := Rat.mul w4 w4
    let w9 := Rat.mul w8 w
    let err := Rat.add
      (Rat.div (Rat.mul (rbAbsUpper cosine) w8) (rnat 1814400))
      (Rat.div (Rat.mul (rbAbsUpper sine) w9) (rnat 19958400))
    let thr := Rat.add m err
    bernsteinSideLoop cosine sine thr shift.lo 0 0 &&
    bernsteinSideLoop cosine sine thr 0 shift.hi 0

/-! ## Section 5: Moment LP & homogenization checkers -/

structure NativeAffine where
  constant : Rat
  linear : Array Rat
  deriving Inhabited

inductive NativeRow where
  | coordinate (i : Nat)
  | complement (i : Nat)
  | product (i j : Nat)
  | leftCap (i j : Nat)
  | rightCap (i j : Nat)
  | bothCaps (i j : Nat)
  | square (a : NativeAffine)
  | path (p : Nat)
  | pathProduct (p i : Nat)
  | pathComplement (p i : Nat)
  deriving Inhabited

def momentCheckPrices (prices : Array Rat) (k : Nat) : Bool :=
  if h : k < prices.size then
    if rle 0 prices[k] then momentCheckPrices prices (k + 1)
    else false
  else true
termination_by prices.size - k

def momentSubSquareRow (n : Nat) (wai : Rat) (aLin : Array Rat) (base j : Nat)
    (quad : Array Rat) : Array Rat :=
  if j < n then
    let aj := aLin[j]!
    let quad' :=
      if aj == 0 then quad
      else
        let idx := base + j
        quad.set! idx (Rat.sub (quad[idx]!) (Rat.mul wai aj))
    momentSubSquareRow n wai aLin base (j + 1) quad'
  else quad
termination_by n - j

def momentSubSquare (n : Nat) (w w2ac : Rat) (aLin : Array Rat) (i : Nat)
    (lin quad : Array Rat) : Array Rat × Array Rat :=
  if i < n then
    let ai := aLin[i]!
    if ai == 0 then
      momentSubSquare n w w2ac aLin (i + 1) lin quad
    else
      let lin' := lin.set! i (Rat.sub (lin[i]!) (Rat.mul w2ac ai))
      let quad' := momentSubSquareRow n (Rat.mul w ai) aLin (i * n) 0 quad
      momentSubSquare n w w2ac aLin (i + 1) lin' quad'
  else (lin, quad)
termination_by n - i

def momentSubPathLin (n : Nat) (w : Rat) (pLin : Array Rat) (i : Nat)
    (lin : Array Rat) : Array Rat :=
  if i < n then
    let ai := pLin[i]!
    let lin' := if ai == 0 then lin else lin.set! i (Rat.sub (lin[i]!) (Rat.mul w ai))
    momentSubPathLin n w pLin (i + 1) lin'
  else lin
termination_by n - i

def momentSubPathProd (n : Nat) (w : Rat) (pLin : Array Rat) (i j : Nat)
    (quad : Array Rat) : Array Rat :=
  if j < n then
    let aj := pLin[j]!
    let quad' :=
      if aj == 0 then quad
      else
        let idx := j * n + i
        quad.set! idx (Rat.sub (quad[idx]!) (Rat.mul w aj))
    momentSubPathProd n w pLin i (j + 1) quad'
  else quad
termination_by n - j

def momentSubPathComp (n : Nat) (w wCap : Rat) (pLin : Array Rat) (i j : Nat)
    (lin quad : Array Rat) : Array Rat × Array Rat :=
  if j < n then
    let aj := pLin[j]!
    if aj == 0 then
      momentSubPathComp n w wCap pLin i (j + 1) lin quad
    else
      let lin' := lin.set! j (Rat.sub (lin[j]!) (Rat.mul wCap aj))
      let idx := j * n + i
      let quad' := quad.set! idx (Rat.add (quad[idx]!) (Rat.mul w aj))
      momentSubPathComp n w wCap pLin i (j + 1) lin' quad'
  else (lin, quad)
termination_by n - j

def momentAccumRow (n : Nat) (cap : Rat) (paths : Array NativeAffine)
    (w : Rat) (row : NativeRow) (const : Rat) (lin quad : Array Rat) :
    Rat × Array Rat × Array Rat :=
  if w == 0 then (const, lin, quad)
  else
    match row with
    | .coordinate i =>
        (const, lin.set! i (Rat.sub (lin[i]!) w), quad)
    | .complement i =>
        (Rat.sub const (Rat.mul w cap), lin.set! i (Rat.add (lin[i]!) w), quad)
    | .product i j =>
        let idx := i * n + j
        (const, lin, quad.set! idx (Rat.sub (quad[idx]!) w))
    | .leftCap i j =>
        let idx := i * n + j
        (const, lin.set! i (Rat.sub (lin[i]!) (Rat.mul w cap)),
         quad.set! idx (Rat.add (quad[idx]!) w))
    | .rightCap i j =>
        let idx := j * n + i
        (const, lin.set! j (Rat.sub (lin[j]!) (Rat.mul w cap)),
         quad.set! idx (Rat.add (quad[idx]!) w))
    | .bothCaps i j =>
        let wCap := Rat.mul w cap
        let lin1 := lin.set! i (Rat.add (lin[i]!) wCap)
        let lin2 := lin1.set! j (Rat.add (lin1[j]!) wCap)
        let idx := i * n + j
        (Rat.sub const (Rat.mul w (Rat.mul cap cap)), lin2,
         quad.set! idx (Rat.sub (quad[idx]!) w))
    | .square a =>
        let ac := a.constant
        let wac := Rat.mul w ac
        let const' := Rat.sub const (Rat.mul wac ac)
        let (lin', quad') := momentSubSquare n w (Rat.add wac wac) a.linear 0 lin quad
        (const', lin', quad')
    | .path p =>
        let pa := paths[p]!
        let const' := Rat.sub const (Rat.mul w pa.constant)
        let lin' := momentSubPathLin n w pa.linear 0 lin
        (const', lin', quad)
    | .pathProduct p i =>
        let pa := paths[p]!
        let lin' := lin.set! i (Rat.sub (lin[i]!) (Rat.mul w pa.constant))
        let quad' := momentSubPathProd n w pa.linear i 0 quad
        (const, lin', quad')
    | .pathComplement p i =>
        let pa := paths[p]!
        let wCap := Rat.mul w cap
        let const' := Rat.sub const (Rat.mul wCap pa.constant)
        let lin0 := lin.set! i (Rat.add (lin[i]!) (Rat.mul w pa.constant))
        let (lin', quad') := momentSubPathComp n w wCap pa.linear i 0 lin0 quad
        (const', lin', quad')

def momentAccumRows (n : Nat) (cap : Rat) (paths : Array NativeAffine)
    (rows : Array NativeRow) (prices : Array Rat) (k : Nat)
    (const : Rat) (lin quad : Array Rat) : Rat × Array Rat × Array Rat :=
  if h : k < rows.size then
    let (const', lin', quad') :=
      momentAccumRow n cap paths (prices[k]!) rows[k] const lin quad
    momentAccumRows n cap paths rows prices (k + 1) const' lin' quad'
  else (const, lin, quad)
termination_by rows.size - k

def momentSubEq0Lin (n : Nat) (e0 : Rat) (i : Nat) (lin : Array Rat) : Array Rat :=
  if i < n then
    momentSubEq0Lin n e0 (i + 1) (lin.set! i (Rat.sub (lin[i]!) e0))
  else lin
termination_by n - i

def momentSubEqRowQuad (n : Nat) (ej : Rat) (base l : Nat) (quad : Array Rat) : Array Rat :=
  if l < n then
    let idx := base + l
    momentSubEqRowQuad n ej base (l + 1) (quad.set! idx (Rat.sub (quad[idx]!) ej))
  else quad
termination_by n - l

def momentAccumEqRows (n : Nat) (eqPrices : Array Rat) (j : Nat)
    (lin quad : Array Rat) : Array Rat × Array Rat :=
  if j < n then
    let ej := eqPrices[j + 1]!
    if ej == 0 then
      momentAccumEqRows n eqPrices (j + 1) lin quad
    else
      let lin' := lin.set! j (Rat.add (lin[j]!) ej)
      let quad' := momentSubEqRowQuad n ej (j * n) 0 quad
      momentAccumEqRows n eqPrices (j + 1) lin' quad'
  else (lin, quad)
termination_by n - j

def momentSumLin (n : Nat) (cap : Rat) (lin : Array Rat) (i : Nat) (acc : Rat) : Rat :=
  if i < n then
    let term := Rat.mul (lin[i]!) cap
    let acc' := if rlt term 0 then Rat.add acc term else acc
    momentSumLin n cap lin (i + 1) acc'
  else acc
termination_by n - i

def momentSumQuadRow (n : Nat) (cap2 : Rat) (quad : Array Rat) (i j : Nat) (acc : Rat) : Rat :=
  if j < n then
    let q := Rat.div (Rat.add (quad[i * n + j]!) (quad[j * n + i]!)) (rnat 2)
    let term := Rat.mul q cap2
    let acc' := if rlt term 0 then Rat.add acc term else acc
    momentSumQuadRow n cap2 quad i (j + 1) acc'
  else acc
termination_by n - j

def momentSumQuad (n : Nat) (cap2 : Rat) (quad : Array Rat) (i : Nat) (acc : Rat) : Rat :=
  if i < n then
    let acc' := momentSumQuadRow n cap2 quad i 0 acc
    momentSumQuad n cap2 quad (i + 1) acc'
  else acc
termination_by n - i

def momentLowerCore (n : Nat) (cap : Rat) (matrix : Array Rat)
    (paths : Array NativeAffine) (rows : Array NativeRow)
    (prices eqPrices : Array Rat) : Rat :=
  let (const1, lin1, quad1) :=
    momentAccumRows n cap paths rows prices 0 0 (Array.replicate n 0) matrix
  let e0 := eqPrices[0]!
  let const2 := if e0 == 0 then const1 else Rat.add const1 e0
  let lin2 := if e0 == 0 then lin1 else momentSubEq0Lin n e0 0 lin1
  let (lin3, quad3) := momentAccumEqRows n eqPrices 0 lin2 quad1
  let sLin := momentSumLin n cap lin3 0 0
  let sQuad := momentSumQuad n (Rat.mul cap cap) quad3 0 0
  Rat.add (Rat.add const2 sLin) sQuad

def momentCheckCore (n : Nat) (cap : Rat) (matrix : Array Rat)
    (paths : Array NativeAffine) (rows : Array NativeRow)
    (prices eqPrices : Array Rat) : Bool :=
  if !rle 0 cap then false
  else if !momentCheckPrices prices 0 then false
  else rlt 0 (momentLowerCore n cap matrix paths rows prices eqPrices)

def homogeneousCheckRow (n : Nat) (li constShift : Rat) (invB : RBounds)
    (pLin pQuad matrix : Array Rat) (base j : Nat) : Bool :=
  if j < n then
    let avg := Rat.div (Rat.add li (pLin[j]!)) (rnat 2)
    let linShift := (rbScale invB avg).lo
    let bound := Rat.add (pQuad[base + j]!) (Rat.add linShift constShift)
    if rle (matrix[base + j]!) bound then
      homogeneousCheckRow n li constShift invB pLin pQuad matrix base (j + 1)
    else false
  else true
termination_by n - j

def homogeneousCheckLoop (n : Nat) (constShift : Rat) (invB : RBounds)
    (pLin pQuad matrix : Array Rat) (i : Nat) : Bool :=
  if i < n then
    if homogeneousCheckRow n (pLin[i]!) constShift invB pLin pQuad matrix (i * n) 0 then
      homogeneousCheckLoop n constShift invB pLin pQuad matrix (i + 1)
    else false
  else true
termination_by n - i

def homogeneousCheckCore (n : Nat) (pConst : Rat) (pLin pQuad : Array Rat)
    (target massLo massHi : Rat) (matrix : Array Rat) : Bool :=
  let invLo := Rat.inv massHi
  let invHi := Rat.inv massLo
  if !(rlt 0 massLo && rle 0 invLo) then false
  else
    let invB : RBounds := ⟨invLo, invHi⟩
    let constShift := (rbScale (rbPow invB 2) (Rat.sub pConst target)).lo
    homogeneousCheckLoop n constShift invB pLin pQuad matrix 0

/-! ## Section 6: Gram domination & affine dual checkers -/

def gramCheckPivots (pivot : Array Rat) (rank k : Nat) : Bool :=
  if k < rank then
    if rle 0 (pivot[k]!) then gramCheckPivots pivot rank (k + 1)
    else false
  else true
termination_by rank - k

def gramDot (n rank : Nat) (factor pivot : Array Rat) (i j k : Nat) (acc : Rat) : Rat :=
  if k < rank then
    let fki := factor[k * n + i]!
    let acc' :=
      if fki == 0 then acc
      else
        let fkj := factor[k * n + j]!
        if fkj == 0 then acc
        else Rat.add acc (Rat.mul (Rat.mul (pivot[k]!) fki) fkj)
    gramDot n rank factor pivot i j (k + 1) acc'
  else acc
termination_by rank - k

def gramCheckRow (n rank : Nat) (mat factor pivot : Array Rat) (i j : Nat) : Bool :=
  if j < n then
    if gramDot n rank factor pivot i j 0 0 == mat[i * n + j]! then
      gramCheckRow n rank mat factor pivot i (j + 1)
    else false
  else true
termination_by n - j

def gramCheckLoop (n rank : Nat) (mat factor pivot : Array Rat) (i : Nat) : Bool :=
  if i < n then
    if gramCheckRow n rank mat factor pivot i 0 then
      gramCheckLoop n rank mat factor pivot (i + 1)
    else false
  else true
termination_by n - i

def gramCheckCore (n rank : Nat) (mat factor pivot : Array Rat) : Bool :=
  gramCheckPivots pivot rank 0 && gramCheckLoop n rank mat factor pivot 0

def affineCheckPrices (price : Array Rat) (m j : Nat) : Bool :=
  if j < m then
    if rle 0 (price[j]!) then affineCheckPrices price m (j + 1)
    else false
  else true
termination_by m - j

def affineAddPricedRow (n : Nat) (pj : Rat) (A : Array Rat) (base i : Nat)
    (priced : Array Rat) : Array Rat :=
  if i < n then
    let aji := A[base + i]!
    let priced' :=
      if aji == 0 then priced
      else priced.set! i (Rat.add (priced[i]!) (Rat.mul pj aji))
    affineAddPricedRow n pj A base (i + 1) priced'
  else priced
termination_by n - i

def affineAccumPriced (n m : Nat) (A price : Array Rat) (j : Nat)
    (priced : Array Rat) : Array Rat :=
  if j < m then
    let pj := price[j]!
    let priced' :=
      if pj == 0 then priced
      else affineAddPricedRow n pj A (j * n) 0 priced
    affineAccumPriced n m A price (j + 1) priced'
  else priced
termination_by m - j

def affineCheckPayments (n : Nat) (box g : Array RBounds) (priced payment : Array Rat)
    (i : Nat) : Bool :=
  if i < n then
    let pay := payment[i]!
    let gi := g[i]!
    let bi := box[i]!
    let pr := priced[i]!
    let rLo := Rat.sub gi.lo pr
    let rHi := Rat.sub gi.hi pr
    if rle pay (Rat.mul rLo bi.lo) && rle pay (Rat.mul rLo bi.hi) &&
       rle pay (Rat.mul rHi bi.lo) && rle pay (Rat.mul rHi bi.hi) then
      affineCheckPayments n box g priced payment (i + 1)
    else false
  else true
termination_by n - i

def affineBoundCheckCore (n m : Nat) (A : Array Rat) (box g : Array RBounds)
    (price payment : Array Rat) : Bool :=
  if !affineCheckPrices price m 0 then false
  else
    let priced := affineAccumPriced n m A price 0 (Array.replicate n 0)
    affineCheckPayments n box g priced payment 0

def affineSumPriceRhs (m : Nat) (rhs price : Array Rat) (j : Nat) (acc : Rat) : Rat :=
  if j < m then
    let pj := price[j]!
    let acc' := if pj == 0 then acc else Rat.add acc (Rat.mul pj (rhs[j]!))
    affineSumPriceRhs m rhs price (j + 1) acc'
  else acc
termination_by m - j

def affineSumPayments (n : Nat) (payment : Array Rat) (i : Nat) (acc : Rat) : Rat :=
  if i < n then
    affineSumPayments n payment (i + 1) (Rat.add acc (payment[i]!))
  else acc
termination_by n - i

def affineBoundValueCore (n m : Nat) (rhs price payment : Array Rat) : Rat :=
  Rat.add (affineSumPriceRhs m rhs price 0 0) (affineSumPayments n payment 0 0)

/-! ## Section 7: Harmonic cap tree checker (`OneDeepStarChecker` / `Row06`) -/

inductive CapMode where
  | direct
  | increasing
  | decreasing

inductive CapTree where
  | leaf (mode : CapMode) (angle : Rat) (root : RBounds)
  | split (left right : CapTree)

def capValueCheck (angle : Rat) (root : RBounds)
    (a0 a1 a2 a3 z s : RBounds) (bound : Rat) : Bool :=
  let r4 := rnat 4
  let r2 := rnat 2
  let sLo2 := Rat.mul s.lo s.lo
  let sHi2 := Rat.mul s.hi s.hi
  let ok :=
    rlt 0 s.lo && rle s.lo s.hi && rle s.hi r2 &&
    rle 0 root.lo && rle 0 root.hi &&
    rle (Rat.mul root.lo root.lo) (Rat.sub 1 (Rat.div sHi2 r4)) &&
    rle (Rat.sub 1 (Rat.div sLo2 r4)) (Rat.mul root.hi root.hi)
  if !ok then false
  else
    let poly := rbEnclose [a0, a1, a2, a3] s
    let series := rbAdd poly (rbMul z (rbPosInv s))
    let prod := rbMul root series
    if !rle (Rat.add angle prod.hi) bound then false
    else acosCheck (Rat.div s.lo r2) angle

def capTreeCheckAux (a0 a1 a2 a3 z : RBounds) (derivCoeffs : List RBounds)
    (bound : Rat) (s : RBounds) : CapTree → Bool
  | .leaf .direct angle root =>
      capValueCheck angle root a0 a1 a2 a3 z s bound
  | .leaf .increasing angle root =>
      if rlt 0 s.lo && rle s.lo s.hi && rle s.hi (rnat 2) &&
          rle 0 (rbEnclose derivCoeffs s).lo then
        capValueCheck angle root a0 a1 a2 a3 z (rbPoint s.hi) bound
      else false
  | .leaf .decreasing angle root =>
      if rlt 0 s.lo && rle s.lo s.hi && rle s.hi (rnat 2) &&
          rle (rbEnclose derivCoeffs s).hi 0 then
        capValueCheck angle root a0 a1 a2 a3 z (rbPoint s.lo) bound
      else false
  | .split l r =>
      capTreeCheckAux a0 a1 a2 a3 z derivCoeffs bound (rbLeft s) l &&
      capTreeCheckAux a0 a1 a2 a3 z derivCoeffs bound (rbRight s) r

def capTreeCheck (a0 a1 a2 a3 z s : RBounds) (bound : Rat) (t : CapTree) : Bool :=
  let derivCoeffs : List RBounds := [
    rbScale z (-4),
    rbPoint 0,
    rbSub (rbScale a1 (rnat 4)) (rbPoint (rnat 2)),
    rbSub (rbScale a2 (rnat 8)) a0,
    rbSub (rbScale a3 (rnat 12)) (rbScale a1 (rnat 2)),
    rbScale a2 (-3),
    rbScale a3 (-4)
  ]
  capTreeCheckAux a0 a1 a2 a3 z derivCoeffs bound s t

/-! ## Section 8: B16 one-deep mask table checker (`B16OneDeepMasks`) -/

def b16MaskCheckAux (columns : Array Nat) (code idx s : Nat) : Bool :=
  if s < 100 then
    if ((columns[s]?.getD 0).testBit idx) == code.testBit s then
      b16MaskCheckAux columns code idx (s + 1)
    else false
  else true
termination_by 100 - s

def b16MaskCheck (full low : Nat) (columns : Array Nat) (code idx : Nat) : Bool :=
  if !full.testBit idx then false
  else
    let deg :=
      (if code.testBit 9 then 1 else 0) +
      (if code.testBit 19 then 1 else 0) +
      (if code.testBit 29 then 1 else 0) +
      (if code.testBit 39 then 1 else 0) +
      (if code.testBit 49 then 1 else 0) +
      (if code.testBit 59 then 1 else 0) +
      (if code.testBit 69 then 1 else 0) +
      (if code.testBit 79 then 1 else 0) +
      (if code.testBit 89 then 1 else 0)
    if low.testBit idx != decide (deg < 7) then false
    else b16MaskCheckAux columns code idx 0

/-! ## Section 9: Rank-1 outer-product sum (`CorrectedLeaf.correctedMatrix`) -/

def addOuterRow (n : Nat) (w : Rat) (v : Array Rat) (base i j : Nat) (mat : Array Rat) : Array Rat :=
  if j < n then
    let vj := v[base + j]!
    let mat' :=
      if vj == 0 then mat
      else
        let idx := i * n + j
        mat.set! idx (Rat.add (mat[idx]!) (Rat.mul w vj))
    addOuterRow n w v base i (j + 1) mat'
  else mat
termination_by n - j

def addOuterLoop (n : Nat) (wk : Rat) (v : Array Rat) (base i : Nat) (mat : Array Rat) : Array Rat :=
  if i < n then
    let vi := v[base + i]!
    let mat' :=
      if vi == 0 then mat
      else addOuterRow n (Rat.mul wk vi) v base i 0 mat
    addOuterLoop n wk v base (i + 1) mat'
  else mat
termination_by n - i

def addOuterSumAux (n m : Nat) (w v : Array Rat) (k : Nat) (mat : Array Rat) : Array Rat :=
  if k < m then
    let wk := w[k]!
    let mat' :=
      if wk == 0 then mat
      else addOuterLoop n wk v (k * n) 0 mat
    addOuterSumAux n m w v (k + 1) mat'
  else mat
termination_by m - k

def correctedMatrixCore (n e q : Nat) (hWeight freq beta vec : Array Rat) : Array Rat :=
  let m0 := Array.replicate (n * n) 0
  let m1 := addOuterSumAux n e hWeight freq 0 m0
  addOuterSumAux n q beta vec 0 m1

/-! ## Section 10: One-deep joint price tree checker (`OneDeepPriceChecker`) -/

def nRadialUpper : List (Rat × Rat) → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, a :: as => Rat.add (Rat.mul p.2 a) (nRadialUpper ps as)

def nRadialCheck : List (Rat × Rat) → RBounds → List Rat → Bool
  | [], _, [] => true
  | p :: ps, box, a :: as =>
      rle 0 p.2 && quadCircleCapCheck p.1 box a && nRadialCheck ps box as
  | _, _, _ => false

inductive NEndpoint where
  | asin (a : Rat)
  | acos (a : Rat)
  | mixed (a b : Rat)

structure NOwner where
  outerAngle : Rat
  radialAngles : List Rat

structure NJointLeaf where
  endpoint : NEndpoint
  commonAngle : Rat
  shellAngles : List Rat
  owner : NOwner
  starIndex : Nat

inductive NJointTree where
  | empty
  | leaf (c : NJointLeaf)
  | ownerSplit (l r : NJointTree)
  | shellSplit (l r : NJointTree)

def nEndpointUpper : NEndpoint → Rat
  | .asin a | .acos a => a
  | .mixed a b => rmax a b

def nEndpointCheck (o t : RBounds) : NEndpoint → Bool
  | .asin a =>
      let om1 := Rat.sub o.lo 1
      rle (Rat.mul om1 om1) (Rat.sub (Rat.mul t.lo t.lo) 1) &&
      asinCheck (Rat.div 1 t.lo) a
  | .acos a =>
      let om1 := Rat.sub o.lo 1
      rlt (Rat.sub (Rat.mul t.hi t.hi) 1) (Rat.mul om1 om1) &&
      quadCircleCapCheck om1 t a
  | .mixed a b =>
      asinCheck (Rat.div 1 t.lo) a &&
      quadCircleCapCheck (Rat.sub o.lo 1) t b

def nOwnerUpper (rOuter : Rat) (rRadial : List (Rat × Rat)) (c : NOwner) : Rat :=
  Rat.add (Rat.mul rOuter c.outerAngle) (nRadialUpper rRadial c.radialAngles)

def nOwnerCheck (outerRadius rOuter : Rat) (rRadial : List (Rat × Rat))
    (box : RBounds) (c : NOwner) : Bool :=
  rle 0 rOuter && quadCircleCapCheck outerRadius box c.outerAngle &&
    nRadialCheck rRadial box c.radialAngles

def nJointLeafCheck (outerRadius rOuter rStar mixVal limitVal : Rat)
    (rRadial : List (Rat × Rat)) (starShells : Array RBounds) (starBounds : Array Rat)
    (m : Nat) (o t : RBounds) (c : NJointLeaf) : Bool :=
  if h : c.starIndex < starShells.size then
    let sShell := starShells[c.starIndex]
    let sBound := starBounds[c.starIndex]!
    let rm := rnat m
    let upper :=
      Rat.add
        (Rat.add
          (Rat.add
            (Rat.add
              (Rat.mul (Rat.sub 1 mixVal) (nEndpointUpper c.endpoint))
              (Rat.div (Rat.mul mixVal c.commonAngle) rm))
            (nRadialUpper rRadial c.shellAngles))
          (Rat.mul rStar sBound))
        (Rat.div (nOwnerUpper rOuter rRadial c.owner) rm)
    let cArg := if m == 1 then Rat.div 1 (Rat.sub o.lo 1) else Rat.div (rnat 2) o.lo
    decide (0 < m) &&
    (rlt 1 o.lo && rlt 1 t.lo && rle 0 mixVal && rle mixVal 1 && rle 0 rStar &&
      (sShell == t) && rlt upper limitVal) &&
    nEndpointCheck o t c.endpoint && asinCheck cArg c.commonAngle &&
    nRadialCheck rRadial t c.shellAngles &&
    nOwnerCheck outerRadius rOuter rRadial o c.owner
  else false

def nJointTreeCheck (outerRadius rOuter rStar mixVal limitVal : Rat)
    (rRadial : List (Rat × Rat)) (starShells : Array RBounds) (starBounds : Array Rat)
    (m : Nat) (o t : RBounds) : NJointTree → Bool
  | .empty => rlt (Rat.add t.hi (rnat 2)) o.lo
  | .leaf c =>
      nJointLeafCheck outerRadius rOuter rStar mixVal limitVal rRadial
        starShells starBounds m o t c
  | .ownerSplit a b =>
      nJointTreeCheck outerRadius rOuter rStar mixVal limitVal rRadial
        starShells starBounds m (rbLeft o) t a &&
      nJointTreeCheck outerRadius rOuter rStar mixVal limitVal rRadial
        starShells starBounds m (rbRight o) t b
  | .shellSplit a b =>
      nJointTreeCheck outerRadius rOuter rStar mixVal limitVal rRadial
        starShells starBounds m o (rbLeft t) a &&
      nJointTreeCheck outerRadius rOuter rStar mixVal limitVal rRadial
        starShells starBounds m o (rbRight t) b

/-! ## Section 4: Nine-shell two-deep candidate enumeration kernel (`TwoDeepCatalogue`) -/

def tdChordA : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6]

def tdChordB : Array Nat :=
  #[2, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 8, 4, 5, 6, 7, 8, 5, 6, 7, 8, 6, 7, 8, 7, 8, 8]

@[inline] def tdRim (a b : Nat) : Bool := ((a + 1) % 9 == b) || ((b + 1) % 9 == a)

@[inline] def tdTarget (a b : Nat) : Nat := if tdRim a b then 1 else 2

@[inline] def tdPop9 (m : UInt32) : Nat :=
  let n := m.toNat &&& 511
  b15Pop4[n &&& 15]! + b15Pop4[(n >>> 4) &&& 15]! + (n >>> 8)

def tdAllAux (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => p k && tdAllAux p k

def tdAllPairsAux (p : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => p (k / 9) (k % 9) && tdAllPairsAux p k

def tdMask9Aux (p : Nat → Bool) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | b + 1, acc =>
      let acc' := if p b then acc ||| b15Bit32 b else acc
      tdMask9Aux p b acc'

def tdRimAdj : Array UInt32 :=
  #[tdMask9Aux (tdRim 0) 9 0, tdMask9Aux (tdRim 1) 9 0, tdMask9Aux (tdRim 2) 9 0,
    tdMask9Aux (tdRim 3) 9 0, tdMask9Aux (tdRim 4) 9 0, tdMask9Aux (tdRim 5) 9 0,
    tdMask9Aux (tdRim 6) 9 0, tdMask9Aux (tdRim 7) 9 0, tdMask9Aux (tdRim 8) 9 0]

def tdBetween : Array UInt32 :=
  Array.ofFn fun i : Fin 27 =>
    let u := tdChordA[i.val]!; let v := tdChordB[i.val]!
    tdMask9Aux (fun c => decide (u < c) && decide (c < v)) 9 0

def tdOutside : Array UInt32 :=
  Array.ofFn fun i : Fin 27 =>
    let u := tdChordA[i.val]!; let v := tdChordB[i.val]!
    tdMask9Aux (fun d => decide (d < u) || decide (v < d)) 9 0

def tdRowAdjLoop (fmask : UInt32) (a : Nat) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | i + 1, acc =>
      let acc' :=
        if b15HasBit32 fmask i then
          let u := tdChordA[i]!; let v := tdChordB[i]!
          if a == u then acc ||| b15Bit32 v
          else if a == v then acc ||| b15Bit32 u
          else acc
        else acc
      tdRowAdjLoop fmask a i acc'

@[inline] def tdRowAdj (fmask : UInt32) (a : Nat) : UInt32 :=
  tdRowAdjLoop fmask a 27 (tdRimAdj[a]!)

def tdBuildAdj (fmask : UInt32) : Array UInt32 :=
  #[tdRowAdj fmask 0, tdRowAdj fmask 1, tdRowAdj fmask 2,
    tdRowAdj fmask 3, tdRowAdj fmask 4, tdRowAdj fmask 5,
    tdRowAdj fmask 6, tdRowAdj fmask 7, tdRowAdj fmask 8]

def tdBuildThirds (adj : Array UInt32) : Array Nat :=
  Array.ofFn fun idx : Fin 81 =>
    tdPop9 (adj[idx.val / 9]! &&& adj[idx.val % 9]!)

def tdSkeletonGood (adj : Array UInt32) (thirds : Array Nat) : Bool :=
  tdAllPairsAux (fun a b => !b15HasBit32 adj[a]! b || decide (thirds[a * 9 + b]! ≤ tdTarget a b)) 81

def tdRWithLeft (adj : Array UInt32) (thirds : Array Nat) : Array UInt32 :=
  Array.ofFn fun a : Fin 9 =>
    tdMask9Aux (fun b => b15HasBit32 adj[a.val]! b && (thirds[a.val * 9 + b]! + 2 == tdTarget a.val b)) 9 0

def tdRWithoutLeft (adj : Array UInt32) (thirds : Array Nat) : Array UInt32 :=
  Array.ofFn fun a : Fin 9 =>
    tdMask9Aux (fun b => b15HasBit32 adj[a.val]! b && (thirds[a.val * 9 + b]! + 1 == tdTarget a.val b)) 9 0

@[inline] def tdRecoverRight (lmask : UInt32) (rWL rWNL : Array UInt32) : UInt32 :=
  tdMask9Aux (fun a =>
    if b15HasBit32 lmask a then
      (((rWL[a]! &&& lmask) ||| (rWNL[a]! &&& ((511 : UInt32) ^^^ lmask))) != (0 : UInt32))
    else
      (rWNL[a]! != (0 : UInt32))) 9 0

@[inline] def tdNoSplitAll (fmask m : UInt32) : Bool :=
  tdAllAux (fun i =>
    !b15HasBit32 fmask i ||
    !(((m &&& tdBetween[i]!) != (0 : UInt32)) && ((m &&& tdOutside[i]!) != (0 : UInt32)))) 27

@[inline] def tdCoreGoodBody (adj : Array UInt32) (thirds : Array Nat)
    (lmask rmask : UInt32) (joined : Bool) : Bool :=
  let jBit := if joined then 1 else 0
  decide (4 ≤ tdPop9 lmask + jBit) &&
  decide (4 ≤ tdPop9 rmask + jBit) &&
  (!joined || (tdPop9 (lmask &&& rmask) == 2)) &&
  tdAllAux (fun a =>
    !b15HasBit32 lmask a ||
    (tdPop9 (adj[a]! &&& lmask) + (if joined && b15HasBit32 rmask a then 1 else 0) == 2)) 9 &&
  tdAllAux (fun a =>
    !b15HasBit32 rmask a ||
    (tdPop9 (adj[a]! &&& rmask) + (if joined && b15HasBit32 lmask a then 1 else 0) == 2)) 9 &&
  tdAllPairsAux (fun a b =>
    !b15HasBit32 adj[a]! b ||
    (thirds[a * 9 + b]! +
      (if b15HasBit32 lmask a && b15HasBit32 lmask b then 1 else 0) +
      (if b15HasBit32 rmask a && b15HasBit32 rmask b then 1 else 0) == tdTarget a b)) 81

def tdCandidatesAux (fmask : UInt32) (adj rWL rWNL : Array UInt32) (thirds : Array Nat) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
      let lmask := x.toUInt32
      let rmask := tdRecoverRight lmask rWL rWNL
      let acc1 :=
        if decide (lmask.toNat ≤ rmask.toNat) && tdNoSplitAll fmask lmask && tdNoSplitAll fmask rmask then
          let acc0 := if tdCoreGoodBody adj thirds lmask rmask false then acc.push (2 * x) else acc
          if tdCoreGoodBody adj thirds lmask rmask true then acc0.push (2 * x + 1) else acc0
        else acc
      tdCandidatesAux fmask adj rWL rWNL thirds fuel (x + 1) acc1

def twoDeepCandidates (fmask : UInt32) : Array Nat :=
  let adj := tdBuildAdj fmask
  let thirds := tdBuildThirds adj
  if tdSkeletonGood adj thirds then
    let rWL := tdRWithLeft adj thirds
    let rWNL := tdRWithoutLeft adj thirds
    tdCandidatesAux fmask adj rWL rWNL thirds 512 0 #[]
  else #[]

/-! ## Section 11: Harmonic proposal & exact rational checker (`Posterior`) -/

@[inline] def harmonicAddCell (arr : Array Rat) (idx : Nat) (delta : Rat) : Array Rat :=
  arr.set! idx (Rat.add (arr[idx]!) delta)

def harmonicLapBndLoop (a f e : Nat) (edges : Array (Nat × Nat)) (weights : Array Rat)
    (k : Nat) (lap bnd : Array Rat) : Array Rat × Array Rat :=
  if k < e then
    let edge := edges[k]!
    let s := edge.1
    let t := edge.2
    let w := weights[k]!
    let (lap', bnd') :=
      if s == t || w == 0 then (lap, bnd)
      else if a ≤ s then
        let si := s - a
        if a ≤ t then
          let ti := t - a
          let nw := Rat.neg w
          let l1 := harmonicAddCell lap (si * f + si) w
          let l2 := harmonicAddCell l1 (ti * f + ti) w
          let l3 := harmonicAddCell l2 (si * f + ti) nw
          let l4 := harmonicAddCell l3 (ti * f + si) nw
          (l4, bnd)
        else
          let l1 := harmonicAddCell lap (si * f + si) w
          let b1 := harmonicAddCell bnd (si * a + t) (Rat.neg w)
          (l1, b1)
      else if a ≤ t then
        let ti := t - a
        let l1 := harmonicAddCell lap (ti * f + ti) w
        let b1 := harmonicAddCell bnd (ti * a + s) (Rat.neg w)
        (l1, b1)
      else (lap, bnd)
    harmonicLapBndLoop a f e edges weights (k + 1) lap' bnd'
  else (lap, bnd)
termination_by e - k

def harmonicLapBnd (a f e : Nat) (edges : Array (Nat × Nat)) (weights : Array Rat) :
    Array Rat × Array Rat :=
  harmonicLapBndLoop a f e edges weights 0 (Array.replicate (f * f) 0) (Array.replicate (f * a) 0)

@[inline] def harmonicFullResp (a : Nat) (resp : Array Rat) (v i : Nat) : Rat :=
  if v < a then (if v == i then 1 else 0)
  else resp[(v - a) * a + i]!

def harmonicBuildDiff (a : Nat) (resp : Array Rat) (s t i : Nat) (acc : Array Rat) : Array Rat :=
  if i < a then
    let d := Rat.sub (harmonicFullResp a resp s i) (harmonicFullResp a resp t i)
    harmonicBuildDiff a resp s t (i + 1) (acc.push d)
  else acc
termination_by a - i

def harmonicPhysGramRow (a : Nat) (wdi : Rat) (diff : Array Rat) (base j : Nat)
    (g : Array Rat) : Array Rat :=
  if j < a then
    let dj := diff[j]!
    let g' := if dj == 0 then g else harmonicAddCell g (base + j) (Rat.mul wdi dj)
    harmonicPhysGramRow a wdi diff base (j + 1) g'
  else g
termination_by a - j

def harmonicPhysGramOuter (a : Nat) (w : Rat) (diff : Array Rat) (i : Nat)
    (g : Array Rat) : Array Rat :=
  if i < a then
    let di := diff[i]!
    let g' := if di == 0 then g else harmonicPhysGramRow a (Rat.mul w di) diff (i * a) 0 g
    harmonicPhysGramOuter a w diff (i + 1) g'
  else g
termination_by a - i

def harmonicPhysGramLoop (a e : Nat) (edges : Array (Nat × Nat)) (weights resp : Array Rat)
    (k : Nat) (g : Array Rat) : Array Rat :=
  if k < e then
    let edge := edges[k]!
    let s := edge.1
    let t := edge.2
    let w := weights[k]!
    let g' :=
      if s == t || w == 0 then g
      else
        let diff := harmonicBuildDiff a resp s t 0 (Array.emptyWithCapacity a)
        harmonicPhysGramOuter a w diff 0 g
    harmonicPhysGramLoop a e edges weights resp (k + 1) g'
  else g
termination_by e - k

def harmonicPhysGram (a e : Nat) (edges : Array (Nat × Nat)) (weights resp : Array Rat) :
    Array Rat :=
  harmonicPhysGramLoop a e edges weights resp 0 (Array.replicate (a * a) 0)

def harmonicPairGramLoop (a k : Nat) (pairs : Array (Nat × Nat)) (coeffs : Array Rat)
    (idx : Nat) (g : Array Rat) : Array Rat :=
  if idx < k then
    let pr := pairs[idx]!
    let u := pr.1
    let v := pr.2
    let c := coeffs[idx]!
    let g' :=
      if u == v || c == 0 then g
      else
        let nc := Rat.neg c
        let g1 := harmonicAddCell g (u * a + u) c
        let g2 := harmonicAddCell g1 (v * a + v) c
        let g3 := harmonicAddCell g2 (u * a + v) nc
        harmonicAddCell g3 (v * a + u) nc
    harmonicPairGramLoop a k pairs coeffs (idx + 1) g'
  else g
termination_by k - idx

def harmonicPairGram (a k : Nat) (pairs : Array (Nat × Nat)) (coeffs : Array Rat) : Array Rat :=
  harmonicPairGramLoop a k pairs coeffs 0 (Array.replicate (a * a) 0)

def harmonicCheckWeights (weights : Array Rat) (e idx : Nat) (acc : Rat) : Bool :=
  if idx < e then
    let w := weights[idx]!
    if rle 0 w then harmonicCheckWeights weights e (idx + 1) (Rat.add acc w)
    else false
  else acc == 1
termination_by e - idx

def harmonicDotLapResp (f a : Nat) (lap resp : Array Rat) (i j k : Nat) (acc : Rat) : Rat :=
  if k < f then
    let lik := lap[i * f + k]!
    let acc' :=
      if lik == 0 then acc
      else
        let rkj := resp[k * a + j]!
        if rkj == 0 then acc else Rat.add acc (Rat.mul lik rkj)
    harmonicDotLapResp f a lap resp i j (k + 1) acc'
  else acc
termination_by f - k

def harmonicCheckBalRow (f a : Nat) (lap bnd resp : Array Rat) (i j : Nat) : Bool :=
  if j < a then
    if Rat.add (harmonicDotLapResp f a lap resp i j 0 0) (bnd[i * a + j]!) == 0 then
      harmonicCheckBalRow f a lap bnd resp i (j + 1)
    else false
  else true
termination_by a - j

def harmonicCheckBal (f a : Nat) (lap bnd resp : Array Rat) (i : Nat) : Bool :=
  if i < f then
    if harmonicCheckBalRow f a lap bnd resp i 0 then
      harmonicCheckBal f a lap bnd resp (i + 1)
    else false
  else true
termination_by f - i

def harmonicArrEqLoop (n : Nat) (x y : Array Rat) (idx : Nat) : Bool :=
  if idx < n then
    if x[idx]! == y[idx]! then harmonicArrEqLoop n x y (idx + 1)
    else false
  else true
termination_by n - idx

def harmonicSchurRow (a : Nat) (bRow fRow : Nat) (nw : Rat) (resp : Array Rat)
    (q : Nat) (g : Array Rat) : Array Rat :=
  if q < a then
    let rq := resp[fRow * a + q]!
    let g' := if rq == 0 then g else harmonicAddCell g (bRow * a + q) (Rat.mul nw rq)
    harmonicSchurRow a bRow fRow nw resp (q + 1) g'
  else g
termination_by a - q

def harmonicSchurGramLoop (a e : Nat) (edges : Array (Nat × Nat)) (weights resp : Array Rat)
    (k : Nat) (g : Array Rat) : Array Rat :=
  if k < e then
    let ed := edges[k]!
    let s := ed.1
    let t := ed.2
    let w := weights[k]!
    let g' :=
      if s == t || w == 0 then g
      else if s < a then
        if t < a then
          let nw := Rat.neg w
          let g1 := harmonicAddCell g (s * a + s) w
          let g2 := harmonicAddCell g1 (t * a + t) w
          let g3 := harmonicAddCell g2 (s * a + t) nw
          harmonicAddCell g3 (t * a + s) nw
        else
          let g1 := harmonicAddCell g (s * a + s) w
          harmonicSchurRow a s (t - a) (Rat.neg w) resp 0 g1
      else if t < a then
        let g1 := harmonicAddCell g (t * a + t) w
        harmonicSchurRow a t (s - a) (Rat.neg w) resp 0 g1
      else g
    harmonicSchurGramLoop a e edges weights resp (k + 1) g'
  else g
termination_by e - k

def harmonicSchurGram (a e : Nat) (edges : Array (Nat × Nat)) (weights resp : Array Rat) :
    Array Rat :=
  harmonicSchurGramLoop a e edges weights resp 0 (Array.replicate (a * a) 0)

def harmonicCheckCore (a f e k : Nat) (edges : Array (Nat × Nat))
    (weights resp : Array Rat) (pairs : Array (Nat × Nat)) (coeffs : Array Rat) : Bool :=
  if !harmonicCheckWeights weights e 0 0 then false
  else
    let (lap, bnd) := harmonicLapBnd a f e edges weights
    if !harmonicCheckBal f a lap bnd resp 0 then false
    else
      let pg := harmonicSchurGram a e edges weights resp
      let qg := harmonicPairGram a k pairs coeffs
      harmonicArrEqLoop (a * a) pg qg 0

/-! Untrusted Gauss-Jordan flat solver for harmonic & minor-LP proposals. -/

def gjNormalizeRow (cols : Nat) (base : Nat) (invD : Rat) (j : Nat) (t : Array Rat) : Array Rat :=
  if j < cols then
    let v := t[base + j]!
    let t' := if v == 0 then t else t.set! (base + j) (Rat.mul v invD)
    gjNormalizeRow cols base invD (j + 1) t'
  else t
termination_by cols - j

def gjElimCellLoop (cols : Nat) (rowBase pivBase : Nat) (mult : Rat) (j : Nat)
    (t : Array Rat) : Array Rat :=
  if j < cols then
    let pv := t[pivBase + j]!
    let t' := if pv == 0 then t else t.set! (rowBase + j) (Rat.sub (t[rowBase + j]!) (Rat.mul mult pv))
    gjElimCellLoop cols rowBase pivBase mult (j + 1) t'
  else t
termination_by cols - j

def gjElimRowsLoop (rows cols k : Nat) (pivBase i : Nat) (t : Array Rat) : Array Rat :=
  if i < rows then
    let t' :=
      if i == k then t
      else
        let rowBase := i * cols
        let mult := t[rowBase + k]!
        if mult == 0 then t
        else gjElimCellLoop cols rowBase pivBase mult 0 t
    gjElimRowsLoop rows cols k pivBase (i + 1) t'
  else t
termination_by rows - i

def gjPivotFlat (rows cols k : Nat) (t : Array Rat) : Array Rat :=
  if k < rows && k < cols then
    let pivBase := k * cols
    let d := t[pivBase + k]!
    if d == 0 then t
    else
      let invD := Rat.inv d
      let t1 := gjNormalizeRow cols pivBase invD 0 t
      gjElimRowsLoop rows cols k pivBase 0 t1
  else t

def gjElimOrderLoop (rows cols : Nat) (order : Array Nat) (idx : Nat) (t : Array Rat) : Array Rat :=
  if idx < order.size then
    gjElimOrderLoop rows cols order (idx + 1) (gjPivotFlat rows cols (order[idx]!) t)
  else t
termination_by order.size - idx

def gjSwapRowLoop (cols baseA baseB j : Nat) (t : Array Rat) : Array Rat :=
  if j < cols then
    let va := t[baseA + j]!
    let vb := t[baseB + j]!
    let t1 := t.set! (baseA + j) vb
    let t2 := t1.set! (baseB + j) va
    gjSwapRowLoop cols baseA baseB (j + 1) t2
  else t
termination_by cols - j

def gjFindPivotRow (rows cols k i : Nat) (t : Array Rat) : Option Nat :=
  if i < rows then
    if t[i * cols + k]! != 0 then some i
    else gjFindPivotRow rows cols k (i + 1) t
  else none
termination_by rows - i

def gjElimRowChoiceLoop (rows cols k : Nat) (t : Array Rat) : Array Rat :=
  if k < rows then
    let t' :=
      match gjFindPivotRow rows cols k k t with
      | none => t
      | some p =>
          let tSwap := if p == k then t else gjSwapRowLoop cols (k * cols) (p * cols) 0 t
          gjPivotFlat rows cols k tSwap
    gjElimRowChoiceLoop rows cols (k + 1) t'
  else t
termination_by rows - k

def harmonicBuildAugRow (f a : Nat) (lap bnd : Array Rat) (i j : Nat) (acc : Array Rat) : Array Rat :=
  if j < f + a then
    let v := if j < f then lap[i * f + j]! else Rat.neg (bnd[i * a + (j - f)]!)
    harmonicBuildAugRow f a lap bnd i (j + 1) (acc.push v)
  else acc
termination_by (f + a) - j

def harmonicBuildAug (f a : Nat) (lap bnd : Array Rat) (i : Nat) (acc : Array Rat) : Array Rat :=
  if i < f then
    harmonicBuildAug f a lap bnd (i + 1) (harmonicBuildAugRow f a lap bnd i 0 acc)
  else acc
termination_by f - i

def harmonicExtractRespRow (f a : Nat) (tbl : Array Rat) (i j : Nat) (acc : Array Rat) : Array Rat :=
  if j < a then
    harmonicExtractRespRow f a tbl i (j + 1) (acc.push (tbl[i * (f + a) + (f + j)]!))
  else acc
termination_by a - j

def harmonicExtractResp (f a : Nat) (tbl : Array Rat) (i : Nat) (acc : Array Rat) : Array Rat :=
  if i < f then
    harmonicExtractResp f a tbl (i + 1) (harmonicExtractRespRow f a tbl i 0 acc)
  else acc
termination_by f - i

def harmonicExtractCoeffs (a k : Nat) (pairs : Array (Nat × Nat)) (g : Array Rat)
    (idx : Nat) (acc : Array Rat) : Array Rat :=
  if idx < k then
    let pr := pairs[idx]!
    harmonicExtractCoeffs a k pairs g (idx + 1) (acc.push (Rat.neg (g[pr.1 * a + pr.2]!)))
  else acc
termination_by k - idx

def harmonicProposeCore (a f e k : Nat) (edges : Array (Nat × Nat)) (weights : Array Rat)
    (pairs : Array (Nat × Nat)) (order : Array Nat) : Array Rat × Array Rat :=
  let (lap, bnd) := harmonicLapBnd a f e edges weights
  let aug := harmonicBuildAug f a lap bnd 0 (Array.emptyWithCapacity (f * (f + a)))
  let solved := gjElimOrderLoop f (f + a) order 0 aug
  let resp := harmonicExtractResp f a solved 0 (Array.emptyWithCapacity (f * a))
  let g := harmonicSchurGram a e edges weights resp
  let coeffs := harmonicExtractCoeffs a k pairs g 0 (Array.emptyWithCapacity k)
  (resp, coeffs)

/-! ## Section 12: Pair-polynomial accumulator & homogeneous matrix proposal (`EndpointStream`) -/

def elemPairAddLin (L R : Nat) (linVal : Rat) (i : Nat) (pLin : Array Rat) : Array Rat :=
  if i < R then
    let pLin' := if L ≤ i then harmonicAddCell pLin i linVal else pLin
    elemPairAddLin L R linVal (i + 1) pLin'
  else pLin
termination_by R - i

def elemPairAddQuadRow (L R : Nat) (qVal : Rat) (base j : Nat) (pQuad : Array Rat) : Array Rat :=
  if j < R then
    let pQuad' := if L ≤ j then harmonicAddCell pQuad (base + j) qVal else pQuad
    elemPairAddQuadRow L R qVal base (j + 1) pQuad'
  else pQuad
termination_by R - j

def elemPairAddQuad (B L R : Nat) (qVal : Rat) (i : Nat) (pQuad : Array Rat) : Array Rat :=
  if i < R then
    let pQuad' := if L ≤ i then elemPairAddQuadRow L R qVal (i * B) L pQuad else pQuad
    elemPairAddQuad B L R qVal (i + 1) pQuad'
  else pQuad
termination_by R - i

def elemPolyLoop (B e : Nat) (lefts rights : Array Nat) (cVals lVals qVals : Array Rat)
    (k : Nat) (pConst : Rat) (pLin pQuad : Array Rat) : Rat × Array Rat × Array Rat :=
  if k < e then
    let L := lefts[k]!
    let R := rights[k]!
    let cV := cVals[k]!
    let lV := lVals[k]!
    let qV := qVals[k]!
    let pConst' := Rat.add pConst cV
    let R' := if R ≤ B then R else B
    let pLin' := if L < R' && lV != 0 then elemPairAddLin L R' lV L pLin else pLin
    let pQuad' := if L < R' && qV != 0 then elemPairAddQuad B L R' qV L pQuad else pQuad
    elemPolyLoop B e lefts rights cVals lVals qVals (k + 1) pConst' pLin' pQuad'
  else (pConst, pLin, pQuad)
termination_by e - k

def elemPolySubPenalty (B : Nat) (cap : Rat) (gapLo gapHi : Array Rat)
    (i : Nat) (pConst : Rat) (pLin : Array Rat) : Rat × Array Rat :=
  if i < B then
    let lo := gapLo[i]!
    let hi := gapHi[i]!
    let pConst' := Rat.sub pConst (Rat.mul lo cap)
    let pLin' := pLin.set! i (Rat.sub (pLin[i]!) (Rat.sub hi lo))
    elemPolySubPenalty B cap gapLo gapHi (i + 1) pConst' pLin'
  else (pConst, pLin)
termination_by B - i

def elemPolyAccum (B e : Nat) (cap : Rat) (lefts rights : Array Nat)
    (cVals lVals qVals gapLo gapHi : Array Rat) : Rat × Array Rat × Array Rat :=
  let (c0, l0, q0) := elemPolyLoop B e lefts rights cVals lVals qVals 0 0
    (Array.replicate B 0) (Array.replicate (B * B) 0)
  let (c1, l1) := elemPolySubPenalty B cap gapLo gapHi 0 c0 l0
  (c1, l1, q0)

def elemPairCoeffs (B : Nat) (cap : Rat) (L R : Nat) (weight ref : Rat)
    (shift cos sin : RBounds) (useSeventh : Bool) (min7 : Rat) : Rat × Rat × Rat :=
  let R' := if R ≤ B then R else B
  let segCnt := if L < R' then R' - L else 0
  let constVal := Rat.sub (Rat.mul (rnat segCnt) cap) ref
  let w2 := Rat.mul (rnat 2) weight
  let energyB := rbScale (rbSub (rbPoint 1) cos) w2
  let linearB := rbScale sin w2
  let width := rmax (Rat.neg shift.lo) shift.hi
  let sinCoeff :=
    if rle 0 sin.lo then Rat.neg (Rat.div (Rat.mul sin.hi shift.hi) (rnat 3))
    else if rle sin.hi 0 then Rat.neg (Rat.div (Rat.mul sin.lo shift.lo) (rnat 3))
    else Rat.neg (Rat.div (Rat.mul (rbAbsUpper sin) width) (rnat 3))
  let baseMin := Rat.add (Rat.sub cos.lo (Rat.div (Rat.mul (rmax cos.hi 0) (rpow width 2)) (rnat 12))) sinCoeff
  let minVal := if useSeventh then rmax baseMin min7 else baseMin
  let qVal := Rat.mul weight minVal
  let cVal := Rat.add (Rat.add energyB.lo (rbScale linearB constVal).lo) (Rat.mul qVal (rpow constVal 2))
  let lVal := Rat.sub (Rat.neg linearB.hi) (Rat.mul (Rat.mul (rnat 2) qVal) constVal)
  (cVal, lVal, qVal)

def decScale30 : Nat := 1000000000000000000000000000000

@[inline] def floorGrid30 (q : Rat) : Rat :=
  let fl : Int := Int.ediv (q.num * Int.ofNat decScale30) (Int.ofNat q.den)
  Rat.divInt fl decScale30

def homogeneousMatrixRow (B : Nat) (li constShift : Rat) (invB : RBounds)
    (pLin pQuad : Array Rat) (base j : Nat) (acc : Array Rat) : Array Rat :=
  if j < B then
    let avg := Rat.div (Rat.add li (pLin[j]!)) (rnat 2)
    let linShift := (rbScale invB avg).lo
    let q := Rat.add (pQuad[base + j]!) (Rat.add linShift constShift)
    homogeneousMatrixRow B li constShift invB pLin pQuad base (j + 1) (acc.push (floorGrid30 q))
  else acc
termination_by B - j

def homogeneousMatrixLoop (B : Nat) (constShift : Rat) (invB : RBounds)
    (pLin pQuad : Array Rat) (i : Nat) (acc : Array Rat) : Array Rat :=
  if i < B then
    homogeneousMatrixLoop B constShift invB pLin pQuad (i + 1)
      (homogeneousMatrixRow B (pLin[i]!) constShift invB pLin pQuad (i * B) 0 acc)
  else acc
termination_by B - i

def homogeneousMatrixCore (B : Nat) (pConst : Rat) (pLin pQuad : Array Rat)
    (target massLo massHi : Rat) : Array Rat :=
  let invB : RBounds := ⟨Rat.inv massHi, Rat.inv massLo⟩
  let constShift := (rbScale (rbPow invB 2) (Rat.sub pConst target)).lo
  homogeneousMatrixLoop B constShift invB pLin pQuad 0 (Array.emptyWithCapacity (B * B))

/-! ## Section 13: Native LDL Gram proposal & Affine Minor-LP proposal -/

def ldlDot (r : Nat) (L pivots : Array Rat) (i k j : Nat) (acc : Rat) : Rat :=
  if j < k then
    let lij := L[i * r + j]!
    let acc' :=
      if lij == 0 then acc
      else
        let lkj := L[k * r + j]!
        if lkj == 0 then acc
        else Rat.add acc (Rat.mul (Rat.mul lij lkj) (pivots[j]!))
    ldlDot r L pivots i k (j + 1) acc'
  else acc
termination_by k - j

def ldlColLoop (r k : Nat) (sub : Array Rat) (pivots : Array Rat) (invPiv : Rat)
    (i : Nat) (L : Array Rat) : Array Rat :=
  if i < r then
    let d := ldlDot r L pivots i k 0 0
    let v := Rat.mul (Rat.sub (sub[i * r + k]!) d) invPiv
    ldlColLoop r k sub pivots invPiv (i + 1) (L.set! (i * r + k) v)
  else L
termination_by r - i

def ldlLoop (r : Nat) (sub : Array Rat) (k : Nat) (L pivots : Array Rat) :
    Array Rat × Array Rat :=
  if k < r then
    let d := ldlDot r L pivots k k 0 0
    let piv := Rat.sub (sub[k * r + k]!) d
    let pivots' := pivots.set! k piv
    let L1 := L.set! (k * r + k) 1
    let L2 :=
      if piv == 0 then ldlColLoop r k sub pivots' 0 (k + 1) L1
      else ldlColLoop r k sub pivots' (Rat.inv piv) (k + 1) L1
    ldlLoop r sub (k + 1) L2 pivots'
  else (L, pivots)
termination_by r - k

def gramSubRow (n r : Nat) (mat : Array Rat) (keep : Array Nat) (ki j : Nat)
    (acc : Array Rat) : Array Rat :=
  if j < r then
    gramSubRow n r mat keep ki (j + 1) (acc.push (mat[ki * n + keep[j]!]!))
  else acc
termination_by r - j

def gramSubMat (n r : Nat) (mat : Array Rat) (keep : Array Nat) (i : Nat)
    (acc : Array Rat) : Array Rat :=
  if i < r then
    gramSubMat n r mat keep (i + 1) (gramSubRow n r mat keep (keep[i]!) 0 acc)
  else acc
termination_by r - i

def gramMulDot (n r : Nat) (L lift : Array Rat) (k i j : Nat) (acc : Rat) : Rat :=
  if j < r then
    let ljk := L[j * r + k]!
    let acc' :=
      if ljk == 0 then acc
      else
        let lji := lift[j * n + i]!
        if lji == 0 then acc else Rat.add acc (Rat.mul ljk lji)
    gramMulDot n r L lift k i (j + 1) acc'
  else acc
termination_by r - j

def gramMulRow (n r : Nat) (L lift : Array Rat) (k i : Nat) (acc : Array Rat) : Array Rat :=
  if i < n then
    gramMulRow n r L lift k (i + 1) (acc.push (gramMulDot n r L lift k i 0 0))
  else acc
termination_by n - i

def gramMulMat (n r : Nat) (L lift : Array Rat) (k : Nat) (acc : Array Rat) : Array Rat :=
  if k < r then
    gramMulMat n r L lift (k + 1) (gramMulRow n r L lift k 0 acc)
  else acc
termination_by r - k

def gramProposeCore (n r : Nat) (mat : Array Rat) (keep : Array Nat) (lift : Array Rat) :
    Array Rat × Array Rat :=
  let sub := gramSubMat n r mat keep 0 (Array.emptyWithCapacity (r * r))
  let (L, pivots) := ldlLoop r sub 0 (Array.replicate (r * r) 0) (Array.replicate r 0)
  let factor := gramMulMat n r L lift 0 (Array.emptyWithCapacity (r * n))
  (factor, pivots)

@[inline] def rfourMin (a b c d : Rat) : Rat := rmin (rmin a b) (rmin c d)

def affineBuildPayment (n : Nat) (box g : Array RBounds) (priced : Array Rat)
    (i : Nat) (acc : Array Rat) : Array Rat :=
  if i < n then
    let bi := box[i]!
    let gi := g[i]!
    let pi := priced[i]!
    let rLo := Rat.sub gi.lo pi
    let rHi := Rat.sub gi.hi pi
    let pay := rfourMin (Rat.mul rLo bi.lo) (Rat.mul rLo bi.hi)
      (Rat.mul rHi bi.lo) (Rat.mul rHi bi.hi)
    affineBuildPayment n box g priced (i + 1) (acc.push pay)
  else acc
termination_by n - i

def affineClipPrices (m : Nat) (raw : Array Rat) (j : Nat) (acc : Array Rat) : Array Rat :=
  if j < m then
    affineClipPrices m raw (j + 1) (acc.push (rmax 0 (raw[j]!)))
  else acc
termination_by m - j

def affineMinorBuildRow (n size : Nat) (A : Array Rat) (g : Array RBounds)
    (rows cols : Array Nat) (ci j : Nat) (acc : Array Rat) : Array Rat :=
  if j < size + 1 then
    let v :=
      if j < size then A[rows[j]! * n + ci]!
      else
        let gi := g[ci]!
        Rat.div (Rat.add gi.lo gi.hi) (rnat 2)
    affineMinorBuildRow n size A g rows cols ci (j + 1) (acc.push v)
  else acc
termination_by (size + 1) - j

def affineMinorBuildMat (n size : Nat) (A : Array Rat) (g : Array RBounds)
    (rows cols : Array Nat) (i : Nat) (acc : Array Rat) : Array Rat :=
  if i < size then
    affineMinorBuildMat n size A g rows cols (i + 1)
      (affineMinorBuildRow n size A g rows cols (cols[i]!) 0 acc)
  else acc
termination_by size - i

def affineMinorScatter (size : Nat) (rows : Array Nat) (solved : Array Rat)
    (i : Nat) (raw : Array Rat) : Array Rat :=
  if i < size then
    let r := rows[i]!
    let v := solved[i * (size + 1) + size]!
    let raw' := if v == 0 then raw else harmonicAddCell raw r v
    affineMinorScatter size rows solved (i + 1) raw'
  else raw
termination_by size - i

def affineExplicitScatter (pairs : Array (Nat × Rat)) (i : Nat) (raw : Array Rat) : Array Rat :=
  if i < pairs.size then
    let p := pairs[i]!
    let raw' := if p.2 == 0 then raw else harmonicAddCell raw p.1 p.2
    affineExplicitScatter pairs (i + 1) raw'
  else raw
termination_by pairs.size - i

inductive NativePriceCode where
  | explicit (pairs : Array (Nat × Rat))
  | minor (rows cols : Array Nat)
  deriving Inhabited

def affineProposeCore (n m : Nat) (A : Array Rat) (box g : Array RBounds)
    (code : NativePriceCode) : Array Rat × Array Rat :=
  let raw :=
    match code with
    | .explicit pairs => affineExplicitScatter pairs 0 (Array.replicate m 0)
    | .minor rows cols =>
        let size := rows.size
        let init := affineMinorBuildMat n size A g rows cols 0 (Array.emptyWithCapacity (size * (size + 1)))
        let solved := gjElimRowChoiceLoop size (size + 1) 0 init
        affineMinorScatter size rows solved 0 (Array.replicate m 0)
  let price := affineClipPrices m raw 0 (Array.emptyWithCapacity m)
  let priced := affineAccumPriced n m A price 0 (Array.replicate n 0)
  let payment := affineBuildPayment n box g priced 0 (Array.emptyWithCapacity n)
  (price, payment)

/-! ## Section 14: Native Ordinary Source Tree & Leaf Evaluator (`OrdinaryStream`) -/

def piBoundsNative : RBounds :=
  ⟨Rat.divInt 314159265358979323846 100000000000000000000,
   Rat.divInt 314159265358979323847 100000000000000000000⟩

def scale18Native : Nat := 1000000000000000000

@[inline] def boundOfFracErr18 (cn : Int) (cd : Nat) (eNum : Int) (eDen : Nat) : RBounds :=
  let cE : Int := cn * Int.ofNat eDen
  let cdE : Int := Int.ofNat cd * eNum
  let dE : Int := Int.ofNat (cd * eDen)
  let s : Int := Int.ofNat scale18Native
  let fl : Int := Int.ediv ((cE - cdE) * s) dE
  let cl : Int := -(Int.ediv ((-(cE + cdE)) * s) dE)
  ⟨Rat.divInt fl scale18Native, Rat.divInt cl scale18Native⟩

@[inline] def cosTurnBound18Native (u : Rat) : RBounds :=
  let x := Rat.mul (Rat.mul (rnat 2) piApprox) u
  let (cn, cd) := cosTaylorFrac x.num x.den
  let eNum : Int := 10 * Int.ofNat u.num.natAbs + Int.ofNat u.den
  let eDen : Nat := radErrDen * u.den
  boundOfFracErr18 cn cd eNum eDen

@[inline] def sinTurnBound18Native (u : Rat) : RBounds :=
  let x := Rat.mul (Rat.mul (rnat 2) piApprox) u
  let (cn, cd) := sinTaylorFrac x.num x.den
  let eNum : Int := 10 * Int.ofNat u.num.natAbs + Int.ofNat u.den
  let eDen : Nat := radErrDen * u.den
  boundOfFracErr18 cn cd eNum eDen

@[inline] def cosineCurvatureCheckNative (lo hi curv : Rat) : Bool :=
  rle 0 lo && rle lo hi && rle hi 1 &&
  (if rle hi (Rat.divInt 1 2) then checkCosTurn hi curv 2
   else if rle (Rat.divInt 1 2) lo then checkCosTurn lo curv 2
   else rle curv (-1))

@[inline] def hessianBoundLoNative (w curv : Rat) : Rat :=
  (rbScale (rbMul (rbPow piBoundsNative 2) (rbPoint (Rat.mul w curv))) (rnat 8)).lo

def ordinaryModelStaticLoop (e : Nat) (weight lo hi curv hWeight : Array Rat) (j : Nat) : Bool :=
  if j < e then
    let w := weight[j]!
    let loj := lo[j]!
    let hij := hi[j]!
    let cj := curv[j]!
    if rle 0 w && rle (hWeight[j]!) (hessianBoundLoNative w cj) &&
       cosineCurvatureCheckNative loj hij cj then
      ordinaryModelStaticLoop e weight lo hi curv hWeight (j + 1)
    else false
  else true
termination_by e - j

def ordinaryAllNonneg (arr : Array Rat) (len i : Nat) : Bool :=
  if i < len then
    if rle 0 (arr[i]!) then ordinaryAllNonneg arr len (i + 1)
    else false
  else true
termination_by len - i

def ordinaryDot (n : Nat) (mat : Array Rat) (base : Nat) (pt : Array Rat)
    (i : Nat) (acc : Rat) : Rat :=
  if i < n then
    let mji := mat[base + i]!
    let acc' := if mji == 0 then acc else Rat.add acc (Rat.mul mji (pt[i]!))
    ordinaryDot n mat base pt (i + 1) acc'
  else acc
termination_by n - i

def ordinaryBuildExtARow (n : Nat) (vec : Array Rat) (base : Nat) (neg : Bool)
    (i : Nat) (acc : Array Rat) : Array Rat :=
  if i < n then
    let v := vec[base + i]!
    let v' := if neg then Rat.neg v else v
    ordinaryBuildExtARow n vec base neg (i + 1) (acc.push v')
  else acc
termination_by n - i

def ordinaryBuildExtALoop (n q : Nat) (vec : Array Rat) (j : Nat) (acc : Array Rat) : Array Rat :=
  if j < q then
    let acc1 := ordinaryBuildExtARow n vec (j * n) false 0 acc
    let acc2 := ordinaryBuildExtARow n vec (j * n) true 0 acc1
    ordinaryBuildExtALoop n q vec (j + 1) acc2
  else acc
termination_by q - j

def ordinaryBuildExtA (n q : Nat) (sysA vec : Array Rat) : Array Rat :=
  ordinaryBuildExtALoop n q vec 0 sysA

def ordinaryBuildExtRhsLoop (q : Nat) (box : Array RBounds) (j : Nat) (acc : Array Rat) : Array Rat :=
  if j < q then
    let bj := box[j]!
    let acc1 := acc.push bj.lo
    let acc2 := acc1.push (Rat.neg bj.hi)
    ordinaryBuildExtRhsLoop q box (j + 1) acc2
  else acc
termination_by q - j

def ordinaryBuildExtRhs (q : Nat) (sysRhs : Array Rat) (box : Array RBounds) : Array Rat :=
  ordinaryBuildExtRhsLoop q box 0 sysRhs

def ordinaryRowPointBounds (n : Nat) (mat : Array Rat) (base : Nat) (neg : Bool)
    (i : Nat) (acc : Array RBounds) : Array RBounds :=
  if i < n then
    let v := mat[base + i]!
    let v' := if neg then Rat.neg v else v
    ordinaryRowPointBounds n mat base neg (i + 1) (acc.push (rbPoint v'))
  else acc
termination_by n - i

def ordinaryProjBoundsLoop (n m q : Nat) (sysA sysRhs : Array Rat) (sysBox : Array RBounds)
    (vec : Array Rat) (rootBox : Array RBounds)
    (loCodes hiCodes : Array NativePriceCode) (j : Nat) : Bool :=
  if j < q then
    let bj := rootBox[j]!
    let gLo := ordinaryRowPointBounds n vec (j * n) false 0 (Array.emptyWithCapacity n)
    let (pLo, payLo) := affineProposeCore n m sysA sysBox gLo (loCodes[j]!)
    if !affineBoundCheckCore n m sysA sysBox gLo pLo payLo then false
    else if !rle bj.lo (affineBoundValueCore n m sysRhs pLo payLo) then false
    else
      let gHi := ordinaryRowPointBounds n vec (j * n) true 0 (Array.emptyWithCapacity n)
      let (pHi, payHi) := affineProposeCore n m sysA sysBox gHi (hiCodes[j]!)
      if !affineBoundCheckCore n m sysA sysBox gHi pHi payHi then false
      else if !rle (Rat.neg bj.hi) (affineBoundValueCore n m sysRhs pHi payHi) then false
      else ordinaryProjBoundsLoop n m q sysA sysRhs sysBox vec rootBox loCodes hiCodes (j + 1)
  else true
termination_by q - j

def ordinaryPhaseBoundsLoop (n m e : Nat) (sysA sysRhs : Array Rat) (sysBox : Array RBounds)
    (freq lo hi : Array Rat) (loPrices hiPrices : Array (Array Rat)) (j : Nat) : Bool :=
  if j < e then
    let zeroPay := Array.replicate n (0 : Rat)
    let gLo := ordinaryRowPointBounds n freq (j * n) false 0 (Array.emptyWithCapacity n)
    let pLo := loPrices[j]!
    if !affineBoundCheckCore n m sysA sysBox gLo pLo zeroPay then false
    else if !rle (lo[j]!) (affineBoundValueCore n m sysRhs pLo zeroPay) then false
    else
      let gHi := ordinaryRowPointBounds n freq (j * n) true 0 (Array.emptyWithCapacity n)
      let pHi := hiPrices[j]!
      if !affineBoundCheckCore n m sysA sysBox gHi pHi zeroPay then false
      else if !rle (Rat.neg (hi[j]!)) (affineBoundValueCore n m sysRhs pHi zeroPay) then false
      else ordinaryPhaseBoundsLoop n m e sysA sysRhs sysBox freq lo hi loPrices hiPrices (j + 1)
  else true
termination_by e - j

def ordinaryAddGradPair (n : Nat) (piSin : RBounds) (w4 : Rat) (freq : Array Rat)
    (base i : Nat) (grad : Array RBounds) : Array RBounds :=
  if i < n then
    let fji := freq[base + i]!
    let grad' :=
      if fji == 0 then grad
      else grad.set! i (rbAdd (grad[i]!) (rbScale piSin (Rat.mul w4 fji)))
    ordinaryAddGradPair n piSin w4 freq base (i + 1) grad'
  else grad
termination_by n - i

def ordinaryLeafCosLoop (n e : Nat) (freq weight lo hi pt : Array Rat)
    (j : Nat) (energyLo : Rat) (grad : Array RBounds) : Option (Rat × Array RBounds) :=
  if j < e then
    let ph := ordinaryDot n freq (j * n) pt 0 0
    if !(rle (lo[j]!) ph && rle ph (hi[j]!)) then none
    else
      let cosB := cosTurnBound18Native ph
      let sinB := sinTurnBound18Native ph
      if !(checkCosTurn ph cosB.lo cosB.hi && checkSinTurn ph sinB.lo sinB.hi) then none
      else
        let w := weight[j]!
        let eTerm := (rbScale (rbSub (rbPoint 1) cosB) (Rat.mul (rnat 2) w)).lo
        let piSin := rbMul piBoundsNative sinB
        let grad' := ordinaryAddGradPair n piSin (Rat.mul (rnat 4) w) freq (j * n) 0 grad
        ordinaryLeafCosLoop n e freq weight lo hi pt (j + 1) (Rat.add energyLo eTerm) grad'
  else some (energyLo, grad)
termination_by e - j

def ordinaryAddShiftRow (n : Nat) (coef : Rat) (vec : Array Rat) (base i : Nat)
    (shift : Array Rat) : Array Rat :=
  if i < n then
    let vji := vec[base + i]!
    let shift' :=
      if vji == 0 then shift
      else shift.set! i (Rat.add (shift[i]!) (Rat.mul coef vji))
    ordinaryAddShiftRow n coef vec base (i + 1) shift'
  else shift
termination_by n - i

def ordinaryLeafCorrLoop (n q : Nat) (vec beta pt : Array Rat) (box : Array RBounds)
    (j : Nat) (ptVal pen : Rat) (shift : Array Rat) : Option (Rat × Rat × Array Rat) :=
  if j < q then
    let bj := box[j]!
    if !rle bj.lo bj.hi then none
    else
      let b := beta[j]!
      let mid := Rat.div (Rat.add bj.lo bj.hi) (rnat 2)
      let diff := Rat.sub (ordinaryDot n vec (j * n) pt 0 0) mid
      let ptVal' := Rat.add ptVal (Rat.mul (Rat.div b (rnat 2)) (rpow diff 2))
      let width := Rat.sub bj.hi bj.lo
      let pen' := Rat.add pen (Rat.div (Rat.mul b (rpow width 2)) (rnat 8))
      let coef := Rat.mul b diff
      let shift' := if coef == 0 then shift else ordinaryAddShiftRow n coef vec (j * n) 0 shift
      ordinaryLeafCorrLoop n q vec beta pt box (j + 1) ptVal' pen' shift'
  else some (ptVal, pen, shift)
termination_by q - j

def ordinaryCombineGrad (n : Nat) (grad : Array RBounds) (shift : Array Rat)
    (i : Nat) (acc : Array RBounds) : Array RBounds :=
  if i < n then
    ordinaryCombineGrad n grad shift (i + 1) (acc.push (rbAdd (grad[i]!) (rbPoint (shift[i]!))))
  else acc
termination_by n - i

def ordinaryGradPtHi (n : Nat) (corrGrad : Array RBounds) (pt : Array Rat)
    (i : Nat) (acc : Rat) : Rat :=
  if i < n then
    let term := (rbScale (corrGrad[i]!) (pt[i]!)).hi
    ordinaryGradPtHi n corrGrad pt (i + 1) (Rat.add acc term)
  else acc
termination_by n - i

inductive NativeTree where
  | empty (code : NativePriceCode)
  | tangent (point : Array Rat) (code : NativePriceCode)
  | split (coord : Nat) (cut : Rat) (left right : NativeTree)

def ordinaryTangentLeafCheckCore (n e q m : Nat) (target : Rat)
    (freq weight lo hi vec beta sysRhs extA : Array Rat) (sysBox : Array RBounds)
    (box : Array RBounds) (pt : Array Rat) (code : NativePriceCode) : Bool :=
  match ordinaryLeafCosLoop n e freq weight lo hi pt 0 0 (Array.replicate n (rbPoint 0)) with
  | none => false
  | some (energyLo, gradBase) =>
      match ordinaryLeafCorrLoop n q vec beta pt box 0 0 0 (Array.replicate n 0) with
      | none => false
      | some (ptVal, pen, shift) =>
          let corrGrad := ordinaryCombineGrad n gradBase shift 0 (Array.emptyWithCapacity n)
          let extRhs := ordinaryBuildExtRhs q sysRhs box
          let mExt := m + q * 2
          let (price, payment) := affineProposeCore n mExt extA sysBox corrGrad code
          if !affineBoundCheckCore n mExt extA sysBox corrGrad price payment then false
          else
            let gradPtHi := ordinaryGradPtHi n corrGrad pt 0 0
            let dualVal := affineBoundValueCore n mExt extRhs price payment
            let lowerVal := Rat.sub (Rat.add (Rat.sub (Rat.add energyLo ptVal) gradPtHi) dualVal) pen
            rlt target lowerVal

def ordinaryEmptyLeafCheckCore (n q m : Nat) (sysRhs extA : Array Rat) (sysBox : Array RBounds)
    (box : Array RBounds) (code : NativePriceCode) : Bool :=
  let extRhs := ordinaryBuildExtRhs q sysRhs box
  let mExt := m + q * 2
  let zeroGrad := Array.replicate n (rbPoint 0)
  let (price, payment) := affineProposeCore n mExt extA sysBox zeroGrad code
  affineBoundCheckCore n mExt extA sysBox zeroGrad price payment &&
  rlt 0 (affineBoundValueCore n mExt extRhs price payment)

def ordinaryTreeCheckCore (n e q m : Nat) (target : Rat)
    (freq weight lo hi vec beta sysRhs extA : Array Rat) (sysBox : Array RBounds)
    (box : Array RBounds) : NativeTree → Bool
  | .empty code => ordinaryEmptyLeafCheckCore n q m sysRhs extA sysBox box code
  | .tangent pt code =>
      ordinaryTangentLeafCheckCore n e q m target freq weight lo hi vec beta sysRhs extA sysBox box pt code
  | .split coord cut left right =>
      if coord < q then
        let bj := box[coord]!
        if rle bj.lo cut && rle cut bj.hi then
          let leftB := box.set! coord ⟨bj.lo, cut⟩
          let rightB := box.set! coord ⟨cut, bj.hi⟩
          ordinaryTreeCheckCore n e q m target freq weight lo hi vec beta sysRhs extA sysBox leftB left &&
          ordinaryTreeCheckCore n e q m target freq weight lo hi vec beta sysRhs extA sysBox rightB right
        else false
      else false

end DiskCovering.N27.Lower.NativeKernel
