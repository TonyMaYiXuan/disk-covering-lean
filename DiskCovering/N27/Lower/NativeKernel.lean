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

end DiskCovering.N27.Lower.NativeKernel
