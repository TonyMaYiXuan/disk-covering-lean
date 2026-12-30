module

@[expose] public section

/-!
Pure `Init`-only computational kernel for the N30 array coverage checker.
Placed in its own precompiled `[[lean_lib]]` (`N30Native`) with zero
`DiskCovering` or `Mathlib` dependencies so Lake compiles only this module
to a native shared library across macOS, Linux, and Windows.
-/

namespace DiskCovering.N30.Lower.NativeKernel

namespace TenDisk

structure Span where
  lo : Int
  hi : Int

def singleton (v : Int) : Span := ⟨v, v⟩

def gap (a b : Span) : Int := max 0 (max (a.lo - b.hi) (b.lo - a.hi))

def magnitude (a : Span) : Int := max (max a.lo (-a.lo)) (max a.hi (-a.hi))

structure Box where
  x : Span
  y : Span

def distanceFloor (a b : Box) : Int := (gap a.x b.x) ^ 2 + (gap a.y b.y) ^ 2

def normCeiling (a : Box) : Int := (magnitude a.x) ^ 2 + (magnitude a.y) ^ 2

def Span.lower (s : Span) : Span := ⟨s.lo, (s.lo + s.hi) / 2⟩
def Span.upper (s : Span) : Span := ⟨(s.lo + s.hi) / 2, s.hi⟩

def Box.splitX (b : Box) : Bool := decide (b.y.hi - b.y.lo ≤ b.x.hi - b.x.lo)
def Box.left (b : Box) : Box := if b.splitX then ⟨b.x.lower, b.y⟩ else ⟨b.x, b.y.lower⟩
def Box.right (b : Box) : Box := if b.splitX then ⟨b.x.upper, b.y⟩ else ⟨b.x, b.y.upper⟩

end TenDisk

namespace NativeSchur

abbrev Table := Array (Array Int)

@[inline] def getAt (t : Table) (i j : Nat) : Int :=
  (t.getD i #[]).getD j 0

@[inline] def setAt (t : Table) (i j : Nat) (v : Int) : Table :=
  if hi : i < t.size then
    let row := t[i]
    if hj : j < row.size then
      let t' := t.set i #[]
      t'.set i (row.set j v) (by simp [t', hi])
    else t
  else t

def collectActive (ak bk : Array Int) (k : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | j + 1, acc =>
    if k < j then
      if ak.getD j 0 != 0 || bk.getD j 0 != 0 then
        collectActive ak bk k j (j :: acc)
      else
        collectActive ak bk k j acc
    else acc

def updateRow (ak bk : Array Int) (p : Int) (i : Nat) (aki bki : Int) :
    List Nat → Table × Table → Table × Table
  | [], st => st
  | j :: rest, (A, B) =>
    let akj := ak.getD j 0
    let bkj := bk.getD j 0
    let da := (aki * akj + bki * bkj) / p
    let db := (aki * bkj - bki * akj) / p
    let aij := getAt A i j - da
    let bij := getAt B i j - db
    let A1 := setAt A i j aij
    let A2 := setAt A1 j i aij
    let B1 := setAt B i j bij
    let B2 := setAt B1 j i (-bij)
    updateRow ak bk p i aki bki rest (A2, B2)

def updateAll (ak bk : Array Int) (p diagShift : Int) :
    List Nat → Table × Table → Table × Table
  | [], st => st
  | i :: rest, (A, B) =>
    let aki := ak.getD i 0
    let bki := bk.getD i 0
    let aii := getAt A i i - (aki * aki + bki * bki + p - 1) / p - diagShift
    let A1 := setAt A i i aii
    updateAll ak bk p diagShift rest (updateRow ak bk p i aki bki rest (A1, B))

@[noinline] def runSchur (n k : Nat) (st : Table × Table) : Bool :=
  if k < n then
    match st with
    | (A, B) =>
      let ak := A.getD k #[]
      let bk := B.getD k #[]
      let p := ak.getD k 0
      if p == 0 then
        if (collectActive ak bk k n []).isEmpty then
          runSchur n (k + 1) (A, B)
        else false
      else if 0 < p then
        let act := collectActive ak bk k n []
        let diagShift : Int := 2 * Int.ofNat (act.length - 1)
        runSchur n (k + 1) (updateAll ak bk p diagShift act (A, B))
      else false
  else true
termination_by n - k

end NativeSchur


/-! === Voronoi Lower-Bound Native Kernels === -/


/-! ## Section 0: `IntStream` — Zero-Allocation Loops & Decoded `Array Int` Cursor -/

namespace IntStream

/-- Tail-recursive index quantifier matching `(List.range n).all f` with zero list allocation. -/
def allIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then allIdxAux n (i + 1) f else false
  else true
termination_by n - i

@[inline] def allIdx (n : Nat) (f : Nat → Bool) : Bool :=
  allIdxAux n 0 f

/-- Tail-recursive index existential matching `(List.range n).any f` with zero list allocation. -/
def anyIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then true else anyIdxAux n (i + 1) f
  else false
termination_by n - i

@[inline] def anyIdx (n : Nat) (f : Nat → Bool) : Bool :=
  anyIdxAux n 0 f

/-- Tail-recursive array quantifier matching `a.toList.all f` with zero list allocation. -/
def allArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then allArrayAux a (i + 1) f else false
  else true
termination_by a.size - i

@[inline] def allArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  allArrayAux a 0 f

/-- Tail-recursive array existential matching `a.toList.any f` with zero list allocation. -/
def anyArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then true else anyArrayAux a (i + 1) f
  else false
termination_by a.size - i

@[inline] def anyArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  anyArrayAux a 0 f

/-- Sum of `bounds[idxs[i]]` for `i ∈ [pos, idxs.size)`, returning `none` if any index is OOB. -/
def sumBoundIdxsAux (bounds : Array Int) (idxs : Array Nat) (pos : Nat) (acc : Int) : Option Int :=
  if h : pos < idxs.size then
    let idx := idxs[pos]
    if bounds.size ≤ idx then none
    else sumBoundIdxsAux bounds idxs (pos + 1) (acc + bounds.getD idx 0)
  else some acc
termination_by idxs.size - pos

@[inline] def sumBoundIdxsArr (bounds : Array Int) (idxs : Array Nat) : Option Int :=
  sumBoundIdxsAux bounds idxs 0 0

@[inline] def readInt (data : Array Int) (pos : Nat) : Option (Int × Nat) :=
  if h : pos < data.size then some (data[pos], pos + 1) else none

@[inline] def readNat (data : Array Int) (pos : Nat) : Option (Nat × Nat) :=
  match readInt data pos with
  | none => none
  | some (x, p1) => if x < 0 then none else some (x.toNat, p1)

@[inline] def readBool (data : Array Int) (pos : Nat) : Option (Bool × Nat) :=
  match readInt data pos with
  | none => none
  | some (x, p1) =>
    if x == 0 then some (false, p1)
    else if x == 1 then some (true, p1)
    else none

@[inline] def readRat (data : Array Int) (pos : Nat) : Option (Rat × Nat) :=
  match readInt data pos with
  | none => none
  | some (num, p1) =>
    match readInt data p1 with
    | none => none
    | some (den, p2) =>
      if den ≤ 0 then none
      else some (mkRat num den.toNat, p2)

@[inline] def readNatPair (data : Array Int) (pos : Nat) : Option ((Nat × Nat) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) => some ((a, b), p2)

@[inline] def readIntPair (data : Array Int) (pos : Nat) : Option ((Int × Int) × Nat) :=
  match readInt data pos with
  | none => none
  | some (a, p1) =>
    match readInt data p1 with
    | none => none
    | some (b, p2) => some ((a, b), p2)

@[inline] def readNatIntPair (data : Array Int) (pos : Nat) : Option ((Nat × Int) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readInt data p1 with
    | none => none
    | some (b, p2) => some ((a, b), p2)

@[inline] def readNatTriple (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) =>
      match readNat data p2 with
      | none => none
      | some (c, p3) => some ((a, b, c), p3)

@[inline] def readNatNatInt (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Int) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) =>
      match readInt data p2 with
      | none => none
      | some (c, p3) => some ((a, b, c), p3)

def readArrayAux {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) : Nat → Nat → Array α → Option (Array α × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readElem data pos with
    | none => none
    | some (x, pos') => readArrayAux readElem data rem pos' (acc.push x)

def readArray {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) (pos : Nat) : Option (Array α × Nat) :=
  match readNat data pos with
  | none => none
  | some (n, p1) => readArrayAux readElem data n p1 (Array.emptyWithCapacity n)

def readList {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) (pos : Nat) : Option (List α × Nat) :=
  match readArray readElem data pos with
  | none => none
  | some (arr, p1) => some (arr.toList, p1)

def readIntArray (data : Array Int) (pos : Nat) : Option (Array Int × Nat) :=
  readArray readInt data pos

def readNatArray (data : Array Int) (pos : Nat) : Option (Array Nat × Nat) :=
  readArray readNat data pos

def readFixedRow (data : Array Int) (cols : Nat) (pos : Nat) : Option (Array Int × Nat) :=
  readArrayAux readInt data cols pos (Array.emptyWithCapacity cols)

def readSquareMatAux (data : Array Int) (n : Nat) :
    Nat → Nat → Array (Array Int) → Option (Array (Array Int) × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readFixedRow data n pos with
    | none => none
    | some (row, pos') => readSquareMatAux data n rem pos' (acc.push row)

def readSquareMat (data : Array Int) (n pos : Nat) : Option (Array (Array Int) × Nat) :=
  readSquareMatAux data n n pos (Array.emptyWithCapacity n)

end IntStream

/-! ## Section 1: `VoronoiK2` — Fast Exact `FixedIv`, Signed `CoordinateMVT`, `BoundaryOracle`, & `FaceAndRadialOracle` -/

namespace VoronoiK2

open IntStream

/-- Fixed power-of-two scale `S = 2^64`. -/
def S : Int := 18446744073709551616

/-- Squared scale `S^2 = 2^128`. -/
def S2 : Int := S * S

/-- Certified 1-ULP endpoints for `π` and `π / 2` at scale `2^64`. -/
def piLo : Int := 57952155664616982739
def piHi : Int := 57952155664616982740
def halfPiLo : Int := 28976077832308491369
def halfPiHi : Int := 28976077832308491370

/-- Certified 128-bit endpoints for `π * 2^128`, `α * 2^128`, and `√(Q² - 1) * 2^128` at N=30 (`Q = 10^9 / 218039432`). -/
def piLo128 : Int := 1069028584064966747859680373161870783300
def piHi128 : Int := 1069028584064966747859680373161870783301
def n30AlphaLo128 : Int := 74795805085205935387084711927243215396
def n30AlphaHi128 : Int := 74795805085205935387084711927243215397
def n30SMaxLo128 : Int := 1523096793155302936696844663478723962668
def n30SMaxHi128 : Int := 1523096793155302936696844663478723962669

/-- Exact floor division `⌊a / d⌋` for positive `d > 0`. -/
@[inline] def fdivPos (a d : Int) : Int := a / d

/-- Exact ceiling division `⌈a / d⌉` for positive `d > 0`. -/
@[inline] def cdivPos (a d : Int) : Int := -((-a) / d)

/-- Exact 128-bit `q * c` interval at scale `2^128` (summed before rounding to `2^64`). -/
@[inline] def mulRat128 (q : Rat) (lo128 hi128 : Int) : Int × Int :=
  let d := Int.ofNat q.den
  if 0 ≤ q.num then (fdivPos (q.num * lo128) d, cdivPos (q.num * hi128) d)
  else (fdivPos (q.num * hi128) d, cdivPos (q.num * lo128) d)

/-- Fast exact floor division `⌊a / 2^64⌋` via bit-shift (equivalent to `fdivPos a S`). -/
@[inline] def fdivS (a : Int) : Int :=
  if 0 ≤ a then Int.ofNat (a.toNat >>> 64)
  else -Int.ofNat ((((-a).toNat - 1) >>> 64) + 1)

/-- Fast exact ceiling division `⌈a / 2^64⌉` via bit-shift (equivalent to `cdivPos a S`). -/
@[inline] def cdivS (a : Int) : Int :=
  -fdivS (-a)

/-- Exact rational comparison `a ≤ b` without `Ord` overhead. -/
@[inline] def ratLe (a b : Rat) : Bool :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

@[inline] def ratNeg (a : Rat) : Rat :=
  mkRat (-a.num) a.den

@[inline] def ratMin (a b : Rat) : Rat :=
  if ratLe a b then a else b

@[inline] def ratMax (a b : Rat) : Rat :=
  if ratLe a b then b else a

@[inline] def ratAdd (a b : Rat) : Rat :=
  mkRat (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)

@[inline] def ratSub (a b : Rat) : Rat :=
  mkRat (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den)

@[inline] def ratMul (a b : Rat) : Rat :=
  mkRat (a.num * b.num) (a.den * b.den)

@[inline] def ratDiv (a b : Rat) : Rat :=
  if 0 < b.num then mkRat (a.num * Int.ofNat b.den) (a.den * b.num.toNat)
  else if b.num < 0 then mkRat (-(a.num * Int.ofNat b.den)) (a.den * (-b.num).toNat)
  else mkRat 0 1

/-- Outward-rounded fixed-point integer interval `[lo / S, hi / S]`. -/
structure FixedIv where
  lo : Int
  hi : Int
  deriving DecidableEq, Inhabited

namespace FixedIv

def zero : FixedIv := ⟨0, 0⟩
def one : FixedIv := ⟨S, S⟩
def pi : FixedIv := ⟨piLo, piHi⟩
def halfPi : FixedIv := ⟨halfPiLo, halfPiHi⟩
def twoPi : FixedIv := ⟨2 * piLo, 2 * piHi⟩

@[inline] def point (r : Int) : FixedIv := ⟨r, r⟩
@[inline] def ofInt (k : Int) : FixedIv := ⟨k * S, k * S⟩

def ofFrac (num den : Int) : FixedIv :=
  if 0 < den then
    ⟨fdivPos (num * S) den, cdivPos (num * S) den⟩
  else if den < 0 then
    ⟨fdivPos ((-num) * S) (-den), cdivPos ((-num) * S) (-den)⟩
  else
    zero

@[inline] def ofRat (q : Rat) : FixedIv := ofFrac q.num (Int.ofNat q.den)

/-- High-precision enclosure of `q * π` at scale `S = 2^64` (0-ULP overshoot for `|q| < 10^10`). -/
@[inline] def mulRatPi (q : Rat) : FixedIv :=
  let denS := Int.ofNat q.den * S
  if 0 ≤ q.num then
    ⟨fdivPos (q.num * piLo128) denS, cdivPos (q.num * piHi128) denS⟩
  else
    ⟨fdivPos (q.num * piHi128) denS, cdivPos (q.num * piLo128) denS⟩

@[inline] def add (a b : FixedIv) : FixedIv := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] def neg (a : FixedIv) : FixedIv := ⟨-a.hi, -a.lo⟩
@[inline] def sub (a b : FixedIv) : FixedIv := ⟨a.lo - b.hi, a.hi - b.lo⟩

@[inline] def scaleInt (k : Int) (a : FixedIv) : FixedIv :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

@[inline] def divPosInt (a : FixedIv) (d : Int) : FixedIv :=
  ⟨fdivPos a.lo d, cdivPos a.hi d⟩

/-- Sign-specialized outward multiplication using bit-shift `fdivS`/`cdivS`. -/
@[inline] def mul (a b : FixedIv) : FixedIv :=
  if 0 ≤ a.lo then
    let mn := if 0 ≤ b.lo then a.lo * b.lo else a.hi * b.lo
    let mx := if 0 ≤ b.hi then a.hi * b.hi else a.lo * b.hi
    ⟨fdivS mn, cdivS mx⟩
  else if a.hi ≤ 0 then
    let mn := if 0 ≤ b.hi then a.lo * b.hi else a.hi * b.hi
    let mx := if 0 ≤ b.lo then a.hi * b.lo else a.lo * b.lo
    ⟨fdivS mn, cdivS mx⟩
  else if 0 ≤ b.lo then
    ⟨fdivS (a.lo * b.hi), cdivS (a.hi * b.hi)⟩
  else if b.hi ≤ 0 then
    ⟨fdivS (a.hi * b.lo), cdivS (a.lo * b.lo)⟩
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨fdivS (min p2 p3), cdivS (max p1 p4)⟩

@[inline] def sq (a : FixedIv) : FixedIv :=
  if 0 ≤ a.lo then
    ⟨fdivS (a.lo * a.lo), cdivS (a.hi * a.hi)⟩
  else if a.hi ≤ 0 then
    ⟨fdivS (a.hi * a.hi), cdivS (a.lo * a.lo)⟩
  else
    let l2 := a.lo * a.lo
    let h2 := a.hi * a.hi
    ⟨0, cdivS (max l2 h2)⟩

@[inline] def absMax (a : FixedIv) : Int :=
  max (Int.ofNat a.lo.natAbs) (Int.ofNat a.hi.natAbs)

@[inline] def hull (a b : FixedIv) : FixedIv := ⟨min a.lo b.lo, max a.hi b.hi⟩
@[inline] def inter (a b : FixedIv) : FixedIv :=
  let nl := max a.lo b.lo
  let nh := min a.hi b.hi
  if nl ≤ nh then ⟨nl, nh⟩ else a

@[inline] def clampNonneg (a : FixedIv) : FixedIv := ⟨max 0 a.lo, max 0 a.hi⟩
@[inline] def clampUnit (a : FixedIv) : FixedIv := ⟨max (-S) a.lo, min S a.hi⟩
@[inline] def clamp (a : FixedIv) (lo hi : Int) : FixedIv := ⟨max lo a.lo, min hi a.hi⟩

@[inline] def midpoint (a : FixedIv) : Int := fdivPos (a.lo + a.hi) 2
@[inline] def halfWidth (a : FixedIv) : Int := max (a.midpoint - a.lo) (a.hi - a.midpoint)

@[inline] def split (a : FixedIv) : FixedIv × FixedIv :=
  let m := a.midpoint
  (⟨a.lo, m⟩, ⟨m, a.hi⟩)

def inv (a : FixedIv) : Option FixedIv :=
  if 0 < a.lo && a.lo ≤ a.hi then
    some ⟨fdivPos S2 a.hi, cdivPos S2 a.lo⟩
  else if a.hi < 0 && a.lo ≤ a.hi then
    some ⟨fdivPos (-S2) (-a.hi), cdivPos (-S2) (-a.lo)⟩
  else
    none

def div (a b : FixedIv) : Option FixedIv :=
  match inv b with
  | some bi => some (mul a bi)
  | none => none

/-- Dependency-free quadratic enclosure of `a x² + b x` via completing the square
intersected with naive evaluation. -/
def quadRange (aIv bIv xIv : FixedIv) : FixedIv :=
  let naive := add (mul aIv (sq xIv)) (mul bIv xIv)
  if 0 < aIv.lo || aIv.hi < 0 then
    match div bIv (scaleInt 2 aIv), div (sq bIv) (scaleInt 4 aIv) with
    | some shift, some vert =>
      let compSq := sub (mul aIv (sq (add xIv shift))) vert
      inter naive compSq
    | _, _ => naive
  else
    naive

def sqrtHiAux (hs : Nat) : Nat :=
  let h0 := Nat.sqrt hs
  if h0 * h0 < hs then h0 + 1 else h0

def sqrt (a : FixedIv) : Option FixedIv :=
  if a.lo < 0 || a.hi < a.lo then
    none
  else
    let ls := a.lo.toNat <<< 64
    let hs := a.hi.toNat <<< 64
    let l := Nat.sqrt ls
    let h := sqrtHiAux hs
    if l * l ≤ ls && hs ≤ h * h then
      some ⟨Int.ofNat l, Int.ofNat h⟩
    else
      none

def sinHornerAux (x2 : FixedIv) : Nat → FixedIv → FixedIv
  | 0, acc => acc
  | k + 1, acc =>
    let d : Int := Int.ofNat ((2 * k + 2) * (2 * k + 3))
    let term := divPosInt (mul acc x2) d
    sinHornerAux x2 k (sub one term)

def cosHornerAux (x2 : FixedIv) : Nat → FixedIv → FixedIv
  | 0, acc => acc
  | k + 1, acc =>
    let d : Int := Int.ofNat ((2 * k + 1) * (2 * k + 2))
    let term := divPosInt (mul acc x2) d
    cosHornerAux x2 k (sub one term)

def sinTaylorIv (x : FixedIv) : FixedIv :=
  mul x (sinHornerAux (sq x) 24 one)

def cosTaylorIv (x : FixedIv) : FixedIv :=
  cosHornerAux (sq x) 24 one

def sinPtRaw (r : Int) : FixedIv :=
  if -7 * S ≤ r && r ≤ 7 * S then
    let res := sinTaylorIv (point r)
    ⟨max (-S) (res.lo - 1), min S (res.hi + 1)⟩
  else
    ⟨-S, S⟩

def cosPtRaw (r : Int) : FixedIv :=
  if -7 * S ≤ r && r ≤ 7 * S then
    let res := cosTaylorIv (point r)
    ⟨max (-S) (res.lo - 1), min S (res.hi + 1)⟩
  else
    ⟨-S, S⟩

/-- Precomputed 514-point `sin/cos` table covering `[0, 2π]` with step `≤ 0.01227 rad`
so `|h| ≤ 0.00614 rad` and 3-term Horner achieves `< 10^-3 ULP` remainder. -/
def trigStep : Int := fdivPos (2 * piHi) 512

def buildTrigTabAux : Nat → Nat → Array (FixedIv × FixedIv) → Array (FixedIv × FixedIv)
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let r : Int := Int.ofNat k * trigStep
    buildTrigTabAux rem (k + 1) (acc.push (sinPtRaw r, cosPtRaw r))

def trigTab : Array (FixedIv × FixedIv) :=
  buildTrigTabAux 514 0 (Array.emptyWithCapacity 514)

/-- Fast certified `(sin r, cos r)` for `0 ≤ r ≤ 2 * piHi` via table + angle-addition. -/
def sinCosPtFastPos (r : Int) : FixedIv × FixedIv :=
  let halfStep := fdivPos trigStep 2
  let k := (fdivPos (r + halfStep) trigStep).toNat
  if hk : k < trigTab.size then
    let (sk, ck) := trigTab[k]
    let h := r - Int.ofNat k * trigStep
    if h == 0 then
      (sk, ck)
    else if -trigStep ≤ h && h ≤ trigStep then
      let hIv := point h
      let h2 := sq hIv
      let t3s := sub one (divPosInt h2 42)
      let t2s := sub one (divPosInt (mul t3s h2) 20)
      let t1s := sub one (divPosInt (mul t2s h2) 6)
      let sh0 := mul hIv t1s
      let sh : FixedIv := ⟨max (-S) (sh0.lo - 1), min S (sh0.hi + 1)⟩
      let t3c := sub one (divPosInt h2 30)
      let t2c := sub one (divPosInt (mul t3c h2) 12)
      let ch0 := sub one (divPosInt (mul t2c h2) 2)
      let ch : FixedIv := ⟨max (-S) (ch0.lo - 1), min S (ch0.hi + 1)⟩
      let sRes := add (mul sk ch) (mul ck sh)
      let cRes := sub (mul ck ch) (mul sk sh)
      (⟨max (-S) sRes.lo, min S sRes.hi⟩, ⟨max (-S) cRes.lo, min S cRes.hi⟩)
    else
      (sinPtRaw r, cosPtRaw r)
  else
    (sinPtRaw r, cosPtRaw r)

/-- Fast certified `(sin r, cos r)` for any `r ∈ Int`. -/
@[inline] def sinCosPtFast (r : Int) : FixedIv × FixedIv :=
  if 0 ≤ r && r ≤ 2 * piHi then sinCosPtFastPos r
  else if -2 * piHi ≤ r && r < 0 then
    let (sp, cp) := sinCosPtFastPos (-r)
    (neg sp, cp)
  else
    (sinPtRaw r, cosPtRaw r)

/-- Fast certified `(sin a, cos a)` on an interval `a`, sharing endpoint trig evaluations. -/
def sinCosIvFast (a : FixedIv) : FixedIv × FixedIv :=
  if a.lo < -7 * S || 7 * S < a.hi || a.hi < a.lo then
    (⟨-S, S⟩, ⟨-S, S⟩)
  else if a.lo == a.hi then
    sinCosPtFast a.lo
  else
    let (sa, ca) := sinCosPtFast a.lo
    let (sb, cb) := sinCosPtFast a.hi
    let sLo0 := min sa.lo sb.lo
    let sHi0 := max sa.hi sb.hi
    let sHitMax :=
      (a.lo ≤ -3 * halfPiLo && -3 * halfPiHi ≤ a.hi) ||
      (a.lo ≤ halfPiHi && halfPiLo ≤ a.hi)
    let sHitMin :=
      (a.lo ≤ -halfPiLo && -halfPiHi ≤ a.hi) ||
      (a.lo ≤ 3 * halfPiHi && 3 * halfPiLo ≤ a.hi)
    let sIv : FixedIv := ⟨max (-S) (if sHitMin then -S else sLo0), min S (if sHitMax then S else sHi0)⟩
    let cLo0 := min ca.lo cb.lo
    let cHi0 := max ca.hi cb.hi
    let cHitMax :=
      (a.lo ≤ -2 * piLo && -2 * piHi ≤ a.hi) ||
      (a.lo ≤ 0 && 0 ≤ a.hi) ||
      (a.lo ≤ 2 * piHi && 2 * piLo ≤ a.hi)
    let cHitMin :=
      (a.lo ≤ -piLo && -piHi ≤ a.hi) ||
      (a.lo ≤ piHi && piLo ≤ a.hi)
    let cIv : FixedIv := ⟨max (-S) (if cHitMin then -S else cLo0), min S (if cHitMax then S else cHi0)⟩
    (sIv, cIv)

@[inline] def sin (a : FixedIv) : FixedIv := (sinCosIvFast a).1
@[inline] def cos (a : FixedIv) : FixedIv := (sinCosIvFast a).2

def certAsinLo (y lo : Int) : Bool :=
  lo == -halfPiHi || (-halfPiLo ≤ lo && lo ≤ halfPiLo && (sinCosPtFast lo).1.hi ≤ y)

def certAsinHi (y hi : Int) : Bool :=
  hi == halfPiHi || (-halfPiLo ≤ hi && hi ≤ halfPiLo && y ≤ (sinCosPtFast hi).1.lo)

def certAcosLo (y lo : Int) : Bool :=
  lo == 0 || (0 ≤ lo && lo ≤ piLo && y ≤ (sinCosPtFast lo).2.lo)

def certAcosHi (y hi : Int) : Bool :=
  hi == piHi || (0 ≤ hi && hi ≤ piLo && (sinCosPtFast hi).2.hi ≤ y)

def certAtanLo (y lo : Int) : Bool :=
  lo == -halfPiHi ||
    (-halfPiLo ≤ lo && lo ≤ halfPiLo &&
      let (s, c) := sinCosPtFast lo
      0 < c.lo && s.hi * S ≤ y * c.lo && s.hi * S ≤ y * c.hi)

def certAtanHi (y hi : Int) : Bool :=
  hi == halfPiHi ||
    (-halfPiLo ≤ hi && hi ≤ halfPiLo &&
      let (s, c) := sinCosPtFast hi
      0 < c.lo && y * c.lo ≤ s.lo * S && y * c.hi ≤ s.lo * S)

def bisectBracket (certLo certHi : Int → Bool) : Nat → Int → Int → Int × Int
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    if hi - lo ≤ 1 then (lo, hi)
    else
      let m := fdivPos (lo + hi) 2
      if certLo m then bisectBracket certLo certHi n m hi
      else if certHi m then bisectBracket certLo certHi n lo m
      else (lo, hi)

def tryMargins (certLo certHi : Int → Bool) (est loDom hiDom : Int) :
    List Int → Option (Int × Int)
  | [] => none
  | m :: ms =>
    let lo := max loDom (est - m)
    let hi := min hiDom (est + m)
    if certLo lo && certHi hi then some (lo, hi)
    else tryMargins certLo certHi est loDom hiDom ms

def newtonAsin (y : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
    let tc := max (-halfPiLo) (min halfPiLo t)
    let (sv, cv) := sinCosPtFast tc
    let sm := fdivPos (sv.lo + sv.hi) 2
    let cm := fdivPos (cv.lo + cv.hi) 2
    if cm ≤ 1024 then tc
    else
      let dt := fdivPos ((y - sm) * S) cm
      newtonAsin y n (max (-halfPiLo) (min halfPiLo (tc + dt)))

def findAsinBracket (y : Int) : Int × Int :=
  if y ≤ -S then (-halfPiHi, -halfPiLo)
  else if S ≤ y then (halfPiLo, halfPiHi)
  else if y == 0 then (0, 0)
  else
    let init :=
      if y > 0 && S - y < S / 10 then
        let d := Int.ofNat (Nat.sqrt ((2 * (S - y).toNat) <<< 64))
        max 0 (halfPiLo - d)
      else if y < 0 && S + y < S / 10 then
        let d := Int.ofNat (Nat.sqrt ((2 * (S + y).toNat) <<< 64))
        min 0 (-halfPiLo + d)
      else
        y
    let est := newtonAsin y 5 init
    match tryMargins (certAsinLo y) (certAsinHi y) est (-halfPiHi) halfPiHi [16, 256, 4096, 65536] with
    | some p => p
    | none => bisectBracket (certAsinLo y) (certAsinHi y) 68 (-halfPiHi) halfPiHi

def asinPtRaw (y : Int) : FixedIv :=
  let (lo, hi) := findAsinBracket y
  if certAsinLo y lo && certAsinHi y hi then ⟨lo, hi⟩
  else ⟨-halfPiHi, halfPiHi⟩

def asin (a : FixedIv) : Option FixedIv :=
  if a.lo < -S || S < a.hi || a.hi < a.lo then
    none
  else if a.lo == a.hi then
    some (asinPtRaw a.lo)
  else
    some ⟨(asinPtRaw a.lo).lo, (asinPtRaw a.hi).hi⟩

def newtonAcos (y : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
    let tc := max 0 (min piLo t)
    let (sv, cv) := sinCosPtFast tc
    let sm := fdivPos (sv.lo + sv.hi) 2
    let cm := fdivPos (cv.lo + cv.hi) 2
    if sm ≤ 1024 then tc
    else
      let dt := fdivPos ((cm - y) * S) sm
      newtonAcos y n (max 0 (min piLo (tc + dt)))

def findAcosBracket (y : Int) : Int × Int :=
  if S ≤ y then (0, 0)
  else if y ≤ -S then (piLo, piHi)
  else if y == 0 then (halfPiLo, halfPiHi)
  else
    let init :=
      if y > 0 && S - y < S / 10 then
        Int.ofNat (Nat.sqrt ((2 * (S - y).toNat) <<< 64))
      else if y < 0 && S + y < S / 10 then
        piLo - Int.ofNat (Nat.sqrt ((2 * (S + y).toNat) <<< 64))
      else
        halfPiLo - y
    let est := newtonAcos y 5 init
    match tryMargins (certAcosLo y) (certAcosHi y) est 0 piHi [16, 256, 4096, 65536] with
    | some p => p
    | none => bisectBracket (certAcosLo y) (certAcosHi y) 68 0 piHi

def acosPtRaw (y : Int) : FixedIv :=
  let (lo, hi) := findAcosBracket y
  if certAcosLo y lo && certAcosHi y hi then ⟨lo, hi⟩
  else ⟨0, piHi⟩

def acos (a : FixedIv) : Option FixedIv :=
  if a.lo < -S || S < a.hi || a.hi < a.lo then
    none
  else if a.lo == a.hi then
    some (acosPtRaw a.lo)
  else
    some ⟨(acosPtRaw a.hi).lo, (acosPtRaw a.lo).hi⟩

def newtonAtanPos (u : Int) : Nat → Int → Int
  | 0, t => t
  | n + 1, t =>
    let tc := max 0 (min halfPiLo t)
    let (sv, cv) := sinCosPtFast tc
    let sm := fdivPos (sv.lo + sv.hi) 2
    let cm := fdivPos (cv.lo + cv.hi) 2
    let num := fdivS ((u * cm - S * sm) * cm)
    let dt := fdivS num
    newtonAtanPos u n (max 0 (min halfPiLo (tc + dt)))

def guessAtanNonneg (y : Int) : Int :=
  if y ≤ S then
    let den := S + fdivPos (fdivS (y * y)) 3
    let init := fdivPos (y * S) den
    newtonAtanPos y 4 init
  else
    let u := fdivPos S2 y
    let den := S + fdivPos (fdivS (u * u)) 3
    let init := fdivPos (u * S) den
    halfPiLo - newtonAtanPos u 4 init

def findAtanBracket (y : Int) : Int × Int :=
  if y == 0 then (0, 0)
  else
    let est := if 0 ≤ y then guessAtanNonneg y else -guessAtanNonneg (-y)
    match tryMargins (certAtanLo y) (certAtanHi y) est (-halfPiHi) halfPiHi [16, 256, 4096, 65536] with
    | some p => p
    | none => bisectBracket (certAtanLo y) (certAtanHi y) 68 (-halfPiHi) halfPiHi

def atanPtRaw (y : Int) : FixedIv :=
  let (lo, hi) := findAtanBracket y
  if certAtanLo y lo && certAtanHi y hi then ⟨lo, hi⟩
  else ⟨-halfPiHi, halfPiHi⟩

def atan (a : FixedIv) : FixedIv :=
  if a.hi < a.lo then
    ⟨-halfPiHi, halfPiHi⟩
  else if a.lo == a.hi then
    atanPtRaw a.lo
  else
    ⟨(atanPtRaw a.lo).lo, (atanPtRaw a.hi).hi⟩

/-- Certified lower bound on `sinc(δ) = sin(δ) / δ` for all `δ ∈ [0, hi]` (since `sin(x)/x` decreases on `(0, π]`). -/
@[inline] def sincLo (hi : Int) : Int :=
  if hi ≤ 0 then S
  else if hi ≤ piLo then
    match div (sinCosPtFast hi).1 (point hi) with
    | some q => max 0 (min S q.lo)
    | none => 0
  else 0

/-- Certified upper bound on `sinc(δ) = sin(δ) / δ` for all `δ ∈ [lo, π]` (since `sin(x)/x` decreases on `(0, π]`). -/
@[inline] def sincHi (lo : Int) : Int :=
  if lo ≤ 0 then S
  else if lo ≤ piLo then
    match div (sinCosPtFast lo).1 (point lo) with
    | some q => max 0 (min S q.hi)
    | none => S
  else S

@[inline] def sincIv (dIv : FixedIv) : FixedIv :=
  let lo := sincLo dIv.hi
  let hi := sincHi dIv.lo
  ⟨min lo hi, max lo hi⟩

end FixedIv

/-- Upper-rounded integer enclosure of `(num / den) * π` at scale `S = 2^64`
(exact match to `FlowDuality.upperPiRat`, `TwoDeepSectorDP.upperPiRat`, and
`FixedSkeletonDP.upperPiRat`). -/
@[inline] def upperPiRat (num den : Int) : Int :=
  (FixedIv.mul (FixedIv.ofFrac num den) FixedIv.pi).hi

/-! ### Boxes, Split Trees, Signed MVT Upper Bounds, Guided Worklists, and Eq. (8) -/

structure Box1 where
  x : FixedIv
  deriving Inhabited

structure Box2 where
  x : FixedIv
  y : FixedIv
  deriving Inhabited

structure Box3 where
  x : FixedIv
  y : FixedIv
  z : FixedIv
  deriving Inhabited

inductive BoxTree (d : Nat) where
  | leaf : BoxTree d
  | split (axis : Fin d) (left right : BoxTree d) : BoxTree d

/-- Guided B&B leaf step result: certified (`ok`), counterexample (`refute`), or split `b'` on `axis`. -/
inductive StepRes (β : Type) where
  | ok : StepRes β
  | refute : StepRes β
  | split (axis : Nat) (b' : β) : StepRes β

@[inline] def Box1.split (b : Box1) : Box1 × Box1 :=
  let (x1, x2) := b.x.split
  (⟨x1⟩, ⟨x2⟩)

@[inline] def Box2.splitAxis (axis : Fin 2) (b : Box2) : Box2 × Box2 :=
  match axis.val with
  | 0 => let (x1, x2) := b.x.split; (⟨x1, b.y⟩, ⟨x2, b.y⟩)
  | _ => let (y1, y2) := b.y.split; (⟨b.x, y1⟩, ⟨b.x, y2⟩)

@[inline] def Box3.splitAxis (axis : Fin 3) (b : Box3) : Box3 × Box3 :=
  match axis.val with
  | 0 => let (x1, x2) := b.x.split; (⟨x1, b.y, b.z⟩, ⟨x2, b.y, b.z⟩)
  | 1 => let (y1, y2) := b.y.split; (⟨b.x, y1, b.z⟩, ⟨b.x, y2, b.z⟩)
  | _ => let (z1, z2) := b.z.split; (⟨b.x, b.y, z1⟩, ⟨b.x, b.y, z2⟩)

def checkTree1 (leafOk : Box1 → Bool) : BoxTree 1 → Box1 → Bool
  | .leaf, b => leafOk b
  | .split _ l r, b =>
    let (b1, b2) := b.split
    checkTree1 leafOk l b1 && checkTree1 leafOk r b2

def checkTree2 (leafOk : Box2 → Bool) : BoxTree 2 → Box2 → Bool
  | .leaf, b => leafOk b
  | .split ax l r, b =>
    let (b1, b2) := b.splitAxis ax
    checkTree2 leafOk l b1 && checkTree2 leafOk r b2

def checkTree3 (leafOk : Box3 → Bool) : BoxTree 3 → Box3 → Bool
  | .leaf, b => leafOk b
  | .split ax l r, b =>
    let (b1, b2) := b.splitAxis ax
    checkTree3 leafOk l b1 && checkTree3 leafOk r b2

def autoCheck1 (leafOk : Box1 → Bool) : Nat → Box1 → Bool
  | 0, b => leafOk b
  | depth + 1, b =>
    if leafOk b then true
    else
      let (b1, b2) := b.split
      autoCheck1 leafOk depth b1 && autoCheck1 leafOk depth b2

def autoCheck2 (leafOk : Box2 → Bool) : Nat → Box2 → Bool
  | 0, b => leafOk b
  | depth + 1, b =>
    if leafOk b then true
    else
      let wx := b.x.hi - b.x.lo
      let wy := b.y.hi - b.y.lo
      let ax : Fin 2 := if wx ≥ wy then ⟨0, by decide⟩ else ⟨1, by decide⟩
      let (b1, b2) := b.splitAxis ax
      autoCheck2 leafOk depth b1 && autoCheck2 leafOk depth b2

def autoCheck3 (leafOk : Box3 → Bool) : Nat → Box3 → Bool
  | 0, b => leafOk b
  | depth + 1, b =>
    if leafOk b then true
    else
      let wx := b.x.hi - b.x.lo
      let wy := b.y.hi - b.y.lo
      let wz := b.z.hi - b.z.lo
      let ax : Fin 3 :=
        if wx ≥ wy && wx ≥ wz then ⟨0, by decide⟩
        else if wy ≥ wz then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      let (b1, b2) := b.splitAxis ax
      autoCheck3 leafOk depth b1 && autoCheck3 leafOk depth b2

/-- Tail-recursive fuel-bounded worklist checker for 1D guided B&B. -/
def worklist1Aux (step : Box1 → StepRes Box1) : Nat → List (Nat × Box1) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist1Aux step fuel rest
    | .refute => false
    | .split _ b' =>
      if d == 0 || b'.x.hi - b'.x.lo ≤ 1 then false
      else
        let (b1, b2) := b'.split
        worklist1Aux step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

/-- Tail-recursive fuel-bounded worklist checker for 2D guided B&B. -/
def worklist2Aux (step : Box2 → StepRes Box2) : Nat → List (Nat × Box2) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist2Aux step fuel rest
    | .refute => false
    | .split ax b' =>
      if d == 0 then false
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        if wx ≤ 1 && wy ≤ 1 then false
        else
          let useX := if ax == 0 then wx > 1 else wy ≤ 1
          let (b1, b2) := if useX then
            let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
          else
            let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
          worklist2Aux step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

/-- Tail-recursive fuel-bounded worklist checker for 3D guided B&B. -/
def worklist3Aux (step : Box3 → StepRes Box3) : Nat → List (Nat × Box3) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist3Aux step fuel rest
    | .refute => false
    | .split ax b' =>
      if d == 0 then false
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        let wz := b'.z.hi - b'.z.lo
        if wx ≤ 1 && wy ≤ 1 && wz ≤ 1 then false
        else
          let chosen :=
            if ax == 0 && wx > 1 then 0
            else if ax == 1 && wy > 1 then 1
            else if ax == 2 && wz > 1 then 2
            else if wx ≥ wy && wx ≥ wz then 0
            else if wy ≥ wz then 1
            else 2
          let (b1, b2) :=
            if chosen == 0 then
              let (x1, x2) := b'.x.split; (⟨x1, b'.y, b'.z⟩, ⟨x2, b'.y, b'.z⟩)
            else if chosen == 1 then
              let (y1, y2) := b'.y.split; (⟨b'.x, y1, b'.z⟩, ⟨b'.x, y2, b'.z⟩)
            else
              let (z1, z2) := b'.z.split; (⟨b'.x, b'.y, z1⟩, ⟨b'.x, b'.y, z2⟩)
          worklist3Aux step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

/-- Optimal directed-MVT anchor `a ∈ [iv.lo, iv.hi]` given derivative enclosure `g`.
When `0 ≤ g.lo`, snaps to `iv.hi` (zero remainder!); when `g.hi ≤ 0`, snaps to `iv.lo` (zero remainder!);
when `g.lo < 0 < g.hi`, picks the exact optimal balance point `(g.hi * hi - g.lo * lo) / (g.hi - g.lo)`. -/
@[inline] def mvtAnchor (iv g : FixedIv) : Int :=
  if 0 ≤ g.lo then iv.hi
  else if g.hi ≤ 0 then iv.lo
  else
    let span := g.hi - g.lo
    let a := fdivPos (g.hi * iv.hi - g.lo * iv.lo) span
    max iv.lo (min iv.hi a)

/-- Certified upper bound (scaled by `S`) on `f(x) - f(a/S)` for all `x ∈ iv` with `f' ∈ g`.
Returns exact `0` whenever `g` is sign-definite and `a` is the maximizing endpoint. -/
@[inline] def mvtRem (iv g : FixedIv) (a : Int) : Int :=
  let rHi := if 0 < g.hi && a < iv.hi then cdivS (g.hi * (iv.hi - a)) else 0
  let rLo := if g.lo < 0 && iv.lo < a then cdivS ((-g.lo) * (a - iv.lo)) else 0
  max rHi rLo

def mvtUpper1 (vm gx : FixedIv) (b : Box1) : Int :=
  let rad := FixedIv.mul (FixedIv.point gx.absMax) (FixedIv.point b.x.halfWidth)
  (FixedIv.add vm rad).hi

def mvtUpper2 (vm gx gy : FixedIv) (b : Box2) : Int :=
  let rx := FixedIv.mul (FixedIv.point gx.absMax) (FixedIv.point b.x.halfWidth)
  let ry := FixedIv.mul (FixedIv.point gy.absMax) (FixedIv.point b.y.halfWidth)
  (FixedIv.add vm (FixedIv.add rx ry)).hi

def mvtUpper3 (vm gx gy gz : FixedIv) (b : Box3) : Int :=
  let rx := FixedIv.mul (FixedIv.point gx.absMax) (FixedIv.point b.x.halfWidth)
  let ry := FixedIv.mul (FixedIv.point gy.absMax) (FixedIv.point b.y.halfWidth)
  let rz := FixedIv.mul (FixedIv.point gz.absMax) (FixedIv.point b.z.halfWidth)
  (FixedIv.add vm (FixedIv.add rx (FixedIv.add ry rz))).hi

def quadMax01UpperIv (aIv bIv : FixedIv) : Int :=
  let v0 : Int := 0
  let v1 : Int := (FixedIv.add aIv bIv).hi
  let base := max v0 v1
  let needInt := aIv.lo < 0 && 0 < bIv.hi && (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0
  if !needInt then
    base
  else
    let algCap := min (-aIv.lo) (cdivPos bIv.hi 2)
    let intHi :=
      if aIv.hi < 0 then
        match FixedIv.div (FixedIv.sq bIv) (FixedIv.scaleInt (-4) aIv) with
        | some q => min algCap q.hi
        | none => algCap
      else
        algCap
    max base intHi

def checkEq8Slice (aIv b0Iv cIv : FixedIv) (seg : Box1) : Bool :=
  if seg.x.hi < seg.x.lo then true
  else
    let halfSeg := FixedIv.divPosInt seg.x 2
    let sHalf := FixedIv.sin halfSeg
    let s2Lo := (FixedIv.sq sHalf).lo
    if s2Lo < cIv.hi then false
    else
      let xm := seg.x.midpoint
      let hw := seg.x.halfWidth
      let (sm, cm) := FixedIv.sinCosPtFast xm
      let fm := FixedIv.divPosInt (FixedIv.sub FixedIv.one cm) 2
      let slope := FixedIv.divPosInt sm 2
      let h2over4 := FixedIv.divPosInt (FixedIv.sq (FixedIv.point hw)) 4
      let dx0 := FixedIv.point (seg.x.lo - xm)
      let dx1 := FixedIv.point (seg.x.hi - xm)
      let lhs0 := FixedIv.add (FixedIv.mul aIv (FixedIv.point seg.x.lo)) b0Iv
      let lhs1 := FixedIv.add (FixedIv.mul aIv (FixedIv.point seg.x.hi)) b0Iv
      let rhs0 := FixedIv.sub (FixedIv.add fm (FixedIv.mul slope dx0)) h2over4
      let rhs1 := FixedIv.sub (FixedIv.add fm (FixedIv.mul slope dx1)) h2over4
      lhs0.hi ≤ rhs0.lo && lhs1.hi ≤ rhs1.lo

@[noinline] def checkEq8Interval (aIv b0Iv cIv : FixedIv) (depth : Nat) (seg : Box1) : Bool :=
  autoCheck1 (checkEq8Slice aIv b0Iv cIv) depth seg

/-! ### Unified `BoundaryOracle` (`C_ij`, `D_cut`, `C_e2`, `C_leaf`) -/

structure BoundarySpec where
  qNum : Int
  qDen : Int
  L : Rat
  pi : Rat
  pj : Rat
  lx : Rat
  le : Rat
  p1i : Rat
  p1j : Rat
  p2i : Rat
  p2j : Rat
  wi : Rat
  wj : Rat
  enforceLo : Bool
  cutMult : Nat
  lMaxSq : Rat

structure BoundaryIv where
  Q : FixedIv
  Q2p1 : FixedIv
  twoQ : FixedIv
  alpha : FixedIv
  dMax : FixedIv
  sMax : FixedIv
  L : FixedIv
  pi : FixedIv
  pj : FixedIv
  lx : FixedIv
  le : FixedIv
  p1i : FixedIv
  p1j : FixedIv
  p2i : FixedIv
  p2j : FixedIv
  wi : FixedIv
  wj : FixedIv
  enforceLo : Bool
  cutMult : Nat
  lMaxSq : FixedIv
  negPiPi : FixedIv
  negPjPi : FixedIv
  negMinPPi : FixedIv
  pMin : FixedIv
  dpJI : FixedIv
  dpIJ : FixedIv
  cutTermLo : Int
  cutTermHi : Int
  dMaxGrid : Int
  isN30Q : Bool
  symPhi : Bool

/-- Precomputed N=30 scale constants (`Q = 10^9 / 218039432`) to avoid recomputing `asin`/`acos`/`sqrt` per query. -/
structure ScaleConsts where
  qIv : FixedIv
  q2p1 : FixedIv
  twoQ : FixedIv
  alphaIv : FixedIv
  dMaxIv : FixedIv
  sMaxIv : FixedIv
  dGrid : Int

def n30ScaleConsts : Option ScaleConsts :=
  let qIv := FixedIv.ofFrac 1000000000 218039432
  let q2 := FixedIv.sq qIv
  let q2p1 := FixedIv.add q2 FixedIv.one
  let twoQ := FixedIv.scaleInt 2 qIv
  match FixedIv.inv qIv, FixedIv.sqrt (FixedIv.sub q2 FixedIv.one) with
  | some invQ, some sMaxIv =>
    match FixedIv.asin invQ, FixedIv.acos invQ with
    | some alphaIv, some dMaxIv =>
      let rem := dMaxIv.hi % 1024
      let dGrid := if rem == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - rem)
      if dGrid ≤ piLo then some ⟨qIv, q2p1, twoQ, alphaIv, dMaxIv, sMaxIv, dGrid⟩ else none
    | _, _ => none
  | _, _ => none

def BoundarySpec.toIv (sp : BoundarySpec) : Option BoundaryIv :=
  if sp.qDen ≤ 0 || sp.qNum ≤ sp.qDen then none
  else
    let isN30 := sp.qNum == 1000000000 && sp.qDen == 218039432
    let scOpt : Option ScaleConsts :=
      if isN30 then n30ScaleConsts
      else
        let qIv := FixedIv.ofFrac sp.qNum sp.qDen
        let q2 := FixedIv.sq qIv
        let q2p1 := FixedIv.add q2 FixedIv.one
        let twoQ := FixedIv.scaleInt 2 qIv
        match FixedIv.inv qIv, FixedIv.sqrt (FixedIv.sub q2 FixedIv.one) with
        | some invQ, some sMaxIv =>
          match FixedIv.asin invQ, FixedIv.acos invQ with
          | some alphaIv, some dMaxIv =>
            let rem := dMaxIv.hi % 1024
            let dGrid := if rem == 0 then dMaxIv.hi else dMaxIv.hi + (1024 - rem)
            if dGrid ≤ piLo then some ⟨qIv, q2p1, twoQ, alphaIv, dMaxIv, sMaxIv, dGrid⟩ else none
          | _, _ => none
        | _, _ => none
    match scOpt with
    | none => none
    | some sc =>
      let piIv := FixedIv.ofRat sp.pi
      let pjIv := FixedIv.ofRat sp.pj
      let minP := ratMin sp.pi sp.pj
      some
        { Q := sc.qIv, Q2p1 := sc.q2p1, twoQ := sc.twoQ, alpha := sc.alphaIv
          dMax := sc.dMaxIv, sMax := sc.sMaxIv
          L := FixedIv.ofRat sp.L, pi := piIv, pj := pjIv
          lx := FixedIv.ofRat sp.lx, le := FixedIv.ofRat sp.le
          p1i := FixedIv.ofRat sp.p1i, p1j := FixedIv.ofRat sp.p1j
          p2i := FixedIv.ofRat sp.p2i, p2j := FixedIv.ofRat sp.p2j
          wi := FixedIv.ofRat sp.wi, wj := FixedIv.ofRat sp.wj
          enforceLo := sp.enforceLo, cutMult := sp.cutMult
          lMaxSq := FixedIv.ofRat sp.lMaxSq
          negPiPi := FixedIv.mulRatPi (ratNeg sp.pi)
          negPjPi := FixedIv.mulRatPi (ratNeg sp.pj)
          negMinPPi := FixedIv.mulRatPi (ratNeg minP)
          pMin := FixedIv.ofRat minP
          dpJI := FixedIv.sub pjIv piIv
          dpIJ := FixedIv.sub piIv pjIv
          cutTermLo := Int.ofNat sp.cutMult * sc.alphaIv.lo
          cutTermHi := Int.ofNat sp.cutMult * sc.alphaIv.hi
          dMaxGrid := sc.dGrid
          isN30Q := isN30
          symPhi := sp.p1i == sp.p1j && sp.p2i == sp.p2j }

structure SBetaPt where
  sx : FixedIv
  cx : FixedIv
  s : FixedIv
  beta : FixedIv
  deriving Inhabited

structure SBetaIv where
  s : FixedIv
  beta : FixedIv
  dsdx : FixedIv
  dbdx : FixedIv

/-- Exact point evaluation of `(sin x, cos x, s(x), β(x))` at `x ∈ [0, piLo]`. -/
def evalSBetaPtRaw (qIv q2p1 twoQ alphaIv : FixedIv) (x : Int) : Option SBetaPt :=
  if x == 0 then
    let s0 := FixedIv.sub qIv FixedIv.one
    some ⟨FixedIv.zero, FixedIv.one, s0, FixedIv.zero⟩
  else
    let (sx, cx) := FixedIv.sinCosPtFast x
    let s2 := FixedIv.clampNonneg (FixedIv.sub q2p1 (FixedIv.mul twoQ cx))
    match FixedIv.sqrt s2 with
    | none => none
    | some sIv =>
      match FixedIv.div sx (FixedIv.sub qIv cx) with
      | none => none
      | some ratio =>
        let betaIv := FixedIv.clamp (FixedIv.atan ratio) 0 alphaIv.hi
        some ⟨sx, cx, sIv, betaIv⟩

/-- Precomputed 257-point 1D `SBetaPt` table for canonical N=30 scale `Q = 10^9 / 218039432`.
Built once at startup (`< 0.5 ms`), giving `O(1)` lookup on every dyadic grid point up to depth 8. -/
structure N30SBetaCache where
  step : Int
  dGrid : Int
  dMaxLo : Int
  pts : Array SBetaPt

def buildN30SBetaAux (qIv q2p1 twoQ alphaIv : FixedIv) (step : Int) :
    Nat → Nat → Array SBetaPt → Array SBetaPt
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let x := Int.ofNat k * step
    let pt := match evalSBetaPtRaw qIv q2p1 twoQ alphaIv x with
      | some v => v
      | none => default
    buildN30SBetaAux qIv q2p1 twoQ alphaIv step rem (k + 1) (acc.push pt)

def n30SBetaCache : N30SBetaCache :=
  let qIv := FixedIv.ofFrac 1000000000 218039432
  let q2p1 := FixedIv.add (FixedIv.sq qIv) FixedIv.one
  let twoQ := FixedIv.scaleInt 2 qIv
  match FixedIv.inv qIv with
  | none => ⟨1, 0, 0, #[]⟩
  | some invQ =>
    match FixedIv.asin invQ, FixedIv.acos invQ with
    | some alphaIv, some dMaxIv =>
      let rem := dMaxIv.hi % 256
      let dGrid := if rem == 0 then dMaxIv.hi else dMaxIv.hi + (256 - rem)
      let step := fdivPos dGrid 256
      let pts := buildN30SBetaAux qIv q2p1 twoQ alphaIv step 257 0 (Array.emptyWithCapacity 257)
      ⟨step, dGrid, dMaxIv.lo, pts⟩
    | _, _ => ⟨1, 0, 0, #[]⟩

@[inline] def evalSBetaPt (p : BoundaryIv) (x : Int) : Option SBetaPt :=
  if p.isN30Q && 0 ≤ x && x ≤ n30SBetaCache.dGrid && x % n30SBetaCache.step == 0 then
    let k := (fdivPos x n30SBetaCache.step).toNat
    if hk : k < n30SBetaCache.pts.size then some n30SBetaCache.pts[k]
    else evalSBetaPtRaw p.Q p.Q2p1 p.twoQ p.alpha x
  else
    evalSBetaPtRaw p.Q p.Q2p1 p.twoQ p.alpha x

/-- Tight monotone enclosure of `(s(x), β(x), ds/dx, dβ/dx)` on `xIv ⊆ [0, dMaxGrid]`.
Exploits strict monotonicity of `sin`, `cos`, `s`, and `β` on `[0, arccos(1/Q)]`. -/
def evalSBetaIv (p : BoundaryIv) (xIv : FixedIv) : Option SBetaIv :=
  if xIv.hi < xIv.lo || xIv.lo < 0 || piLo < xIv.hi then none
  else if xIv.lo == xIv.hi then
    match evalSBetaPt p xIv.lo with
    | none => none
    | some pt =>
      let s2 := FixedIv.sq pt.s
      match FixedIv.div (FixedIv.mul p.Q pt.sx) pt.s,
            FixedIv.div (FixedIv.sub (FixedIv.mul p.Q pt.cx) FixedIv.one) s2 with
      | some dsdx, some dbdx => some ⟨pt.s, pt.beta, dsdx, dbdx⟩
      | _, _ => none
  else
    match evalSBetaPt p xIv.lo, evalSBetaPt p xIv.hi with
    | some pa, some pb =>
      let sIv : FixedIv := ⟨pa.s.lo, pb.s.hi⟩
      let betaLo := min pa.beta.lo pb.beta.lo
      let betaHi := if xIv.hi ≤ p.dMax.lo then pb.beta.hi else p.alpha.hi
      let betaIv : FixedIv := ⟨max 0 betaLo, min p.alpha.hi betaHi⟩
      -- On `[0, dMaxGrid] ⊆ [0, π/2]`: `sin` increases, `cos` decreases.
      let sx : FixedIv := if xIv.hi ≤ halfPiLo then ⟨pa.sx.lo, pb.sx.hi⟩ else FixedIv.sin xIv
      let cx : FixedIv := ⟨pb.cx.lo, pa.cx.hi⟩
      let s2 := FixedIv.clampNonneg (FixedIv.sub p.Q2p1 (FixedIv.mul p.twoQ cx))
      match FixedIv.div (FixedIv.mul p.Q sx) sIv,
            FixedIv.div (FixedIv.sub (FixedIv.mul p.Q cx) FixedIv.one) s2 with
      | some dsdx, some dbdx => some ⟨sIv, betaIv, dsdx, dbdx⟩
      | _, _ => none
    | _, _ => none

/-- Dependency-free boundary objective evaluation using `sinc` factorization, Form 1/2 `η`,
and `quadRange` for `edge`, `φ_i`, and `φ_j`. -/
def evalBoundaryObjFast (p : BoundaryIv)
    (si sj bi bj dIv r2cl ell : FixedIv) (branch : Nat) (etaIv : FixedIv)
    (useLeInD : Bool) : FixedIv :=
  let scIv := FixedIv.sincIv dIv
  let halfProd := FixedIv.divPosInt (FixedIv.mul (FixedIv.mul si sj) scIv) 2
  let (dCoeff0, edge) :=
    if useLeInD && 0 < p.le.lo then
      -- If `lx < 0`, absorb `-lx * ell²` into `-le * ell` via `le_eff = le + lx_lo * ell_hi`.
      let (leEff, edgeLx) :=
        if 0 ≤ p.lx.lo then
          (p.le, FixedIv.mul (FixedIv.neg p.lx) (FixedIv.divPosInt r2cl 4))
        else
          (FixedIv.add p.le (FixedIv.mul ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩), FixedIv.zero)
      if 0 < leEff.lo then
        -- `ell ≥ √(s_i s_j) * sin(d/2) = (√(s_i s_j) / 2) * sinc(d/2) * d` for ALL `d ∈ [0, π]`
        let sincHalf : FixedIv := ⟨FixedIv.sincLo (cdivPos dIv.hi 2), S⟩
        let sqrtSiSj := match FixedIv.sqrt (FixedIv.mul si sj) with
          | some v => v
          | none => FixedIv.zero
        let leFactor := FixedIv.divPosInt (FixedIv.mul leEff (FixedIv.mul sqrtSiSj sincHalf)) 2
        (FixedIv.add halfProd leFactor, edgeLx)
      else
        (halfProd, FixedIv.quadRange (FixedIv.neg p.lx) (FixedIv.neg p.le) ell)
    else
      (halfProd, FixedIv.quadRange (FixedIv.neg p.lx) (FixedIv.neg p.le) ell)
  let angMinusArea :=
    if branch == 2 then
      -- Form 2: `(L + p_i - dCoeff0) * d - p_i * π + (p_i - p_j) * eta_j`
      FixedIv.add
        (FixedIv.add (FixedIv.mul (FixedIv.sub (FixedIv.add p.L p.pi) dCoeff0) dIv) p.negPiPi)
        (FixedIv.mul p.dpIJ etaIv)
    else
      -- Form 1: `(L + p_j - dCoeff0) * d - p_j * π + (p_j - p_i) * eta_i`
      FixedIv.add
        (FixedIv.add (FixedIv.mul (FixedIv.sub (FixedIv.add p.L p.pj) dCoeff0) dIv) p.negPjPi)
        (FixedIv.mul p.dpJI etaIv)
  let phiI := FixedIv.quadRange p.p2i p.p1i si
  let phiJ := FixedIv.quadRange p.p2j p.p1j sj
  let psiI := FixedIv.mul p.wi (FixedIv.sub bi p.alpha)
  let psiJ := FixedIv.mul p.wj (FixedIv.sub bj p.alpha)
  FixedIv.add
    (FixedIv.add (FixedIv.add angMinusArea edge) (FixedIv.sub phiI phiJ))
    (FixedIv.add psiI psiJ)

/-- Direct point-tight boundary objective evaluation (uses `sd` directly without `sinc` division). -/
def evalBoundaryObjPoint (p : BoundaryIv)
    (si sj bi bj dIv sd ell : FixedIv) (branch : Nat) (etaIv : FixedIv) : FixedIv :=
  let area := FixedIv.divPosInt (FixedIv.mul (FixedIv.mul si sj) sd) 2
  let ang :=
    if branch == 2 then
      FixedIv.add (FixedIv.add (FixedIv.mul (FixedIv.add p.L p.pi) dIv) p.negPiPi)
        (FixedIv.mul p.dpIJ etaIv)
    else
      FixedIv.add (FixedIv.add (FixedIv.mul (FixedIv.add p.L p.pj) dIv) p.negPjPi)
        (FixedIv.mul p.dpJI etaIv)
  let edge := FixedIv.quadRange (FixedIv.neg p.lx) (FixedIv.neg p.le) ell
  let phiI := FixedIv.quadRange p.p2i p.p1i si
  let phiJ := FixedIv.quadRange p.p2j p.p1j sj
  let psiI := FixedIv.mul p.wi (FixedIv.sub bi p.alpha)
  let psiJ := FixedIv.mul p.wj (FixedIv.sub bj p.alpha)
  FixedIv.add
    (FixedIv.add (FixedIv.add (FixedIv.sub ang area) edge) (FixedIv.sub phiI phiJ))
    (FixedIv.add psiI psiJ)

/-- Direct `evalBoundaryObjIv` wrapper (used by `checkBoundaryTree`). -/
def evalBoundaryObjIv (p : BoundaryIv)
    (si sj bi bj dIv sd r2cl ell etaI : FixedIv) : FixedIv :=
  let area := FixedIv.divPosInt (FixedIv.mul (FixedIv.mul si sj) sd) 2
  let ang := FixedIv.add
    (FixedIv.add (FixedIv.mul (FixedIv.add p.L p.pj) dIv) p.negPjPi)
    (FixedIv.mul p.dpJI etaI)
  let edge := FixedIv.quadRange (FixedIv.neg p.lx) (FixedIv.neg p.le) ell
  let phiI := FixedIv.quadRange p.p2i p.p1i si
  let phiJ := FixedIv.quadRange p.p2j p.p1j sj
  let psiI := FixedIv.mul p.wi (FixedIv.sub bi p.alpha)
  let psiJ := FixedIv.mul p.wj (FixedIv.sub bj p.alpha)
  let _ := r2cl
  FixedIv.add
    (FixedIv.add (FixedIv.add (FixedIv.sub ang area) edge) (FixedIv.sub phiI phiJ))
    (FixedIv.add psiI psiJ)

/-- Choose smooth `η` branch: returns `(branch, etaAngle)` where:
- `branch == 1`: `etaAngle = η_i = atan(dy_i / dx_i)`
- `branch == 2`: `etaAngle = η_j = atan(dy_j / dx_j)` (Form 2, dependency-free in `δ`!)
- `branch == 3`: `etaAngle = η_i = π/2 - atan(dx_i / dy_i)`
- `branch == 0`: non-smooth fallback `η_i ∈ [0, π]`. -/
def evalEtaBranchFast (dxi dxj dyi dyj r2 : FixedIv) : Nat × FixedIv :=
  if 0 < r2.lo && 0 < dxi.lo then
    match FixedIv.div dyi dxi with
    | some q => (1, FixedIv.clamp (FixedIv.atan q) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else if 0 < r2.lo && 0 < dxj.lo then
    match FixedIv.div dyj dxj with
    | some q => (2, FixedIv.clamp (FixedIv.atan q) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else if 0 < r2.lo && 0 < dyi.lo then
    match FixedIv.div dxi dyi with
    | some q => (3, FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi)
    | none => (0, ⟨0, piHi⟩)
  else
    (0, ⟨0, piHi⟩)

def evalEtaBranchIv (dIv dxi dxj dyi dyj r2 : FixedIv) : Nat × FixedIv :=
  let (br, ang) := evalEtaBranchFast dxi dxj dyi dyj r2
  if br == 2 then
    (2, FixedIv.clamp (FixedIv.sub (FixedIv.sub FixedIv.pi dIv) ang) 0 piHi)
  else
    (br, ang)

def evalGrad3Iv (p : BoundaryIv) (bi bj : SBetaIv)
    (sd cd dxi dxj dyi dyj r2 rIv : FixedIv) : Option (FixedIv × FixedIv × FixedIv) :=
  match FixedIv.inv r2, FixedIv.inv rIv with
  | some invR2, some invR =>
    let detaDsi := FixedIv.inter (FixedIv.mul (FixedIv.neg dyi) invR2) ⟨-invR.hi, 0⟩
    let detaDsj := FixedIv.inter (FixedIv.mul dyj invR2) ⟨0, invR.hi⟩
    let sjOverR := FixedIv.mul bj.s invR
    let detaDd := FixedIv.inter (FixedIv.mul (FixedIv.neg (FixedIv.mul bj.s dxj)) invR2)
      ⟨-sjOverR.hi, sjOverR.hi⟩
    let dxiCl := FixedIv.inter dxi ⟨-rIv.hi, rIv.hi⟩
    let dxjCl := FixedIv.inter dxj ⟨-rIv.hi, rIv.hi⟩
    let xiOverR := FixedIv.inter (FixedIv.mul dxi invR) ⟨-S, S⟩
    let xjOverR := FixedIv.inter (FixedIv.mul dxj invR) ⟨-S, S⟩
    let half : Int := 2
    let gSi := FixedIv.sub
      (FixedIv.add
        (FixedIv.add
          (FixedIv.add (FixedIv.neg (FixedIv.divPosInt (FixedIv.mul bj.s sd) half)) p.p1i)
          (FixedIv.mul (FixedIv.scaleInt 2 p.p2i) bi.s))
        (FixedIv.mul p.dpJI detaDsi))
      (FixedIv.divPosInt
        (FixedIv.add (FixedIv.mul p.lx dxiCl) (FixedIv.mul p.le xiOverR)) half)
    let gSj := FixedIv.sub
      (FixedIv.add
        (FixedIv.sub
          (FixedIv.sub (FixedIv.neg (FixedIv.divPosInt (FixedIv.mul bi.s sd) half)) p.p1j)
          (FixedIv.mul (FixedIv.scaleInt 2 p.p2j) bj.s))
        (FixedIv.mul p.dpJI detaDsj))
      (FixedIv.divPosInt
        (FixedIv.add (FixedIv.mul p.lx dxjCl) (FixedIv.mul p.le xjOverR)) half)
    let sisj := FixedIv.mul bi.s bj.s
    let gD := FixedIv.sub
      (FixedIv.add
        (FixedIv.sub (FixedIv.add p.L p.pj)
          (FixedIv.divPosInt (FixedIv.mul sisj cd) half))
        (FixedIv.mul p.dpJI detaDd))
      (FixedIv.mul
        (FixedIv.divPosInt (FixedIv.add p.lx (FixedIv.mul p.le invR)) half)
        (FixedIv.mul sisj sd))
    let gXi := FixedIv.add (FixedIv.mul gSi bi.dsdx) (FixedIv.mul p.wi bi.dbdx)
    let gXj := FixedIv.add (FixedIv.mul gSj bj.dsdx) (FixedIv.mul p.wj bj.dbdx)
    some (gXi, gXj, gD)
  | _, _ => none

/-- Evaluate `F` at anchor `(ax, ay)` with `dIv` (either point or tiny surface interval),
returning `(valIv, r2Iv)`. -/
def evalBoundaryAnchorIv (p : BoundaryIv) (branch : Nat) (ax ay : Int) (dIv : FixedIv) :
    Option (FixedIv × FixedIv) :=
  match evalSBetaPt p ax, evalSBetaPt p ay with
  | some pti, some ptj =>
    let sd := FixedIv.sin dIv
    let sd2 := FixedIv.sin (FixedIv.divPosInt dIv 2)
    let sd2sq := FixedIv.sq sd2
    let ds := FixedIv.sub pti.s ptj.s
    let r2 := FixedIv.clampNonneg
      (FixedIv.add (FixedIv.sq ds) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul pti.s ptj.s) sd2sq)))
    match FixedIv.sqrt (FixedIv.divPosInt r2 4) with
    | none => none
    | some ell =>
      let dxi := FixedIv.add ds (FixedIv.scaleInt 2 (FixedIv.mul ptj.s sd2sq))
      let dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (FixedIv.mul pti.s sd2sq))
      let dyi := FixedIv.mul ptj.s sd
      let dyj := FixedIv.mul pti.s sd
      let etaOpt : Option (Nat × FixedIv) :=
        if branch == 1 && 0 < dxi.lo then
          (FixedIv.div dyi dxi).map (fun q => (1, FixedIv.clamp (FixedIv.atan q) 0 piHi))
        else if branch == 2 && 0 < dxj.lo then
          (FixedIv.div dyj dxj).map (fun q => (2, FixedIv.clamp (FixedIv.atan q) 0 piHi))
        else if branch == 3 && 0 < dyi.lo then
          (FixedIv.div dxi dyi).map (fun q =>
            (3, FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi))
        else none
      match etaOpt with
      | none => none
      | some (br, etaAng) =>
        some (evalBoundaryObjPoint p pti.s ptj.s pti.beta ptj.beta dIv sd ell br etaAng, r2)
  | _, _ => none

def evalBoundaryMidIv (p : BoundaryIv) (branch : Nat) (b : Box3) : Option FixedIv :=
  (evalBoundaryAnchorIv p branch b.x.midpoint b.y.midpoint (FixedIv.point b.z.midpoint)).map Prod.fst

/-- Exact 1D diagonal check (`r² = 0`, i.e., `x_i = x_j = x ∈ [0, dMax]`, `δ = 0`). -/
def boundaryDiagStep (p : BoundaryIv) (boundRaw : Int) (b : Box1) : StepRes Box1 :=
  if b.x.hi < b.x.lo then .ok
  else
    match evalSBetaIv p b.x with
    | none => .refute
    | some bx =>
      let dp1 := FixedIv.sub p.p1i p.p1j
      let dp2 := FixedIv.sub p.p2i p.p2j
      let wSum := FixedIv.add p.wi p.wj
      let sCl : FixedIv := ⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩
      let nat := FixedIv.add
        (FixedIv.add p.negMinPPi (FixedIv.quadRange dp2 dp1 sCl))
        (FixedIv.mul wSum (FixedIv.sub bx.beta p.alpha))
      if nat.hi ≤ boundRaw then .ok
      else
        -- 1D derivative `dF_diag/dx = ((p1i - p1j) + 2(p2i - p2j) s) ds/dx + (wi + wj) dβ/dx`
        let gS := FixedIv.add dp1 (FixedIv.mul (FixedIv.scaleInt 2 dp2) bx.s)
        let gx := FixedIv.add (FixedIv.mul gS bx.dsdx) (FixedIv.mul wSum bx.dbdx)
        let ax := mvtAnchor b.x gx
        let rx := mvtRem b.x gx ax
        match evalSBetaPt p ax with
        | none => .split 0 b
        | some pt =>
          let va := FixedIv.add
            (FixedIv.add p.negMinPPi (FixedIv.quadRange dp2 dp1 pt.s))
            (FixedIv.mul wSum (FixedIv.sub pt.beta p.alpha))
          if va.hi + rx ≤ boundRaw then .ok
          else if 0 ≤ ax && ax ≤ p.dMax.lo && boundRaw < va.lo then .refute
          else .split 0 b

/-- Exact 1D diagonal check (`r² = 0`, `x ∈ [0, D_max]`, `s ∈ [Q - 1, √(Q² - 1)]`).
Uses exact `Rat` vertex/endpoint arithmetic when `w_i + w_j = 0` (`0`-ULP overshoot at exact
rational maxima!), and falls back to 1D Signed-MVT on `[0, p.dMax.hi]` otherwise. -/
def checkBoundaryDiag (sp : BoundarySpec) (p : BoundaryIv) (boundRaw : Int) : Bool :=
  let wSumQ := ratAdd sp.wi sp.wj
  if wSumQ.num == 0 then
    let dp1 := ratSub sp.p1i sp.p1j
    let dp2 := ratSub sp.p2i sp.p2j
    let q := mkRat sp.qNum sp.qDen.toNat
    let s0 := ratSub q (mkRat 1 1)
    let q2m1 := ratSub (ratMul q q) (mkRat 1 1)
    let v0 := FixedIv.add p.negMinPPi
      (FixedIv.ofRat (ratAdd (ratMul dp1 s0) (ratMul dp2 (ratMul s0 s0))))
    -- Exact 0-ULP algebraic test for `F_diag(D_max) = -min(pi,pj)π + dp2*(q²-1) + dp1*√(q²-1) ≤ boundRaw/S`.
    let v1Ok : Bool :=
      let rhsQ := ratSub (mkRat (boundRaw - p.negMinPPi.hi) S.toNat) (ratMul dp2 q2m1)
      let rQ := ratMul (ratMul dp1 dp1) q2m1
      if 0 ≤ dp1.num then
        0 ≤ rhsQ.num && ratLe rQ (ratMul rhsQ rhsQ)
      else
        0 ≤ rhsQ.num || ratLe (ratMul rhsQ rhsQ) rQ
    if 0 ≤ dp2.num then
      -- Convex quadratic on `[s0, s1]`: exact max is at an endpoint.
      v0.hi ≤ boundRaw && v1Ok
    else
      -- Concave quadratic `dp2 * s² + dp1 * s ≤ -dp1² / (4 dp2)` for all `s ∈ ℝ`.
      let vStarQ := ratDiv (ratNeg (ratMul dp1 dp1)) (ratMul (mkRat 4 1) dp2)
      let vStar := FixedIv.add p.negMinPPi (FixedIv.ofRat vStarQ)
      if vStar.hi ≤ boundRaw then true
      else
        -- Check if vertex lies outside `[s0, s1]` (monotone on `[s0, s1]`)
        let g0 := ratAdd dp1 (ratMul (mkRat 2 1) (ratMul dp2 s0))
        if g0.num ≤ 0 then v0.hi ≤ boundRaw
        else
          let g1 := FixedIv.add (FixedIv.ofRat dp1)
            (FixedIv.mul (FixedIv.ofRat (ratMul (mkRat 2 1) dp2)) p.sMax)
          if 0 ≤ g1.lo then v1Ok
          else false
  else
    worklist1Aux (boundaryDiagStep p boundRaw) 512 [(32, ⟨⟨0, p.dMax.hi⟩⟩)]

/-- Tight 4-line diagonal-angle enclosure (`r² > 0`, `enforceLo = true`, `δ > 0`):
when `β'(x) ≥ b'_lo > 0` on `hull(b.x, b.y)`, `|s_i - s_j| ≤ (s'_hi / b'_lo) δ`, so
`|dx_i / dy_i| ≤ K` and `η_i ∈ [π/2 - atan(K), π/2 + atan(K)]`. -/
def diagEtaClampIv (p : BoundaryIv) (bx by_ : FixedIv) (sLo zHi : Int) : Option FixedIv :=
  if !(p.enforceLo && 0 < zHi && zHi < piLo && 0 < sLo) then none
  else
    let xHull := FixedIv.hull bx by_
    match evalSBetaIv p xHull with
    | none => none
    | some bh =>
      if !(0 < bh.dbdx.lo) then none
      else
        let sc := FixedIv.sincLo zHi
        if sc ≤ 0 then none
        else
          let den1 := FixedIv.mul (FixedIv.mul bh.dbdx (FixedIv.point sLo)) (FixedIv.point sc)
          let (sh, ch) := FixedIv.sinCosPtFast (cdivPos zHi 2)
          if !(0 < ch.lo) then none
          else
            match FixedIv.div (FixedIv.point bh.dsdx.hi) den1, FixedIv.div sh ch with
            | some k1, some k2 =>
              let kHi := (FixedIv.add k1 k2).hi
              let atK := FixedIv.atanPtRaw kHi
              let lo := max 0 (halfPiLo - atK.hi)
              let hi := min piHi (halfPiHi + atK.hi)
              some ⟨lo, hi⟩
            | _, _ => none

/-- Compute exact `δ_len` interval `[dLenLo, dLenHi]` when `r² = lMaxSq` can constrain `δ`,
returning `none` if `r² > lMaxSq` everywhere (box infeasible!), or `some (dLenLo, dLenHi, cIv, active)`. -/
def computeDLenBounds (p : BoundaryIv) (bi bj : SBetaIv) :
    Option (Int × Int × FixedIv × Bool) :=
  let dsMin : Int := max 0 (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))
  let remHi := p.lMaxSq.hi - (FixedIv.sq (FixedIv.point dsMin)).lo
  if remHi < 0 then none
  else
    let twoSiSj := FixedIv.scaleInt 2 (FixedIv.mul bi.s bj.s)
    let numCos := FixedIv.sub (FixedIv.add (FixedIv.sq bi.s) (FixedIv.sq bj.s)) p.lMaxSq
    match FixedIv.div numCos twoSiSj with
    | none => some (0, piHi, ⟨-S, S⟩, false)
    | some cIv =>
      if S < cIv.lo then none
      else if cIv.hi ≤ -S then some (piHi, piHi, cIv, false)
      else
        let cCl := FixedIv.clampUnit cIv
        match FixedIv.acos cCl with
        | none => some (0, piHi, cIv, false)
        | some dLenIv =>
          let smoothActive := (-S < cIv.lo) && (cIv.hi < S)
          some (dLenIv.lo, dLenIv.hi, cIv, smoothActive)

/-- Exact 0-ULP 128-bit evaluation of `F(D_max, D_max, 2α)` for N=30 (`cutMult = 0`).
At `(D_max, D_max, 2α)`: `s = √(Q²-1)`, `r² = 4(Q²-1)/Q²`, `ell = s/Q`, `η_i = η_j = π/2 - α`, `ψ = 0`. -/
def n30Corner2AlphaIv (sp : BoundarySpec) : Option FixedIv :=
  if sp.qNum == 1000000000 && sp.qDen == 218039432 && sp.cutMult == 0 then
    let q := mkRat 125000000 27254929
    let q2 := ratMul q q
    let q2m1 := ratSub q2 (mkRat 1 1)
    let ratio := ratDiv q2m1 q2
    let cRat := ratSub (ratMul (ratSub sp.p2i sp.p2j) q2m1) (ratMul sp.lx ratio)
    let pSum := ratAdd sp.pi sp.pj
    let cAlpha := ratAdd (ratMul (mkRat 2 1) sp.L) pSum
    let cPi := ratDiv (ratNeg pSum) (mkRat 2 1)
    let cSqrt := ratSub (ratSub (ratSub sp.p1i sp.p1j) (ratDiv sp.le q)) ratio
    let (lo0, hi0) := (fdivPos (cRat.num * S2) (Int.ofNat cRat.den), cdivPos (cRat.num * S2) (Int.ofNat cRat.den))
    let (lo1, hi1) := mulRat128 cAlpha n30AlphaLo128 n30AlphaHi128
    let (lo2, hi2) := mulRat128 cPi piLo128 piHi128
    let (lo3, hi3) := mulRat128 cSqrt n30SMaxLo128 n30SMaxHi128
    some ⟨fdivS (lo0 + lo1 + lo2 + lo3), cdivS (hi0 + hi1 + hi2 + hi3)⟩
  else none

/-- Fast guided 3D step for `BoundaryOracle` (for `r² > 0`, after 1D diagonal check):
1. O(1) domain tightening of `b.z` via `|β_i - β_j|`, `β_i + cutMult α + β_j`, and `d_len`.
2. Tight natural interval check (`sinc`, Form 1/2 `η`, `quadRange`, `-le*ell` into `δ`, and
   diagonal-angle `η` clamp near `r² = 0`).
3. 2D curved-surface chain-rule Signed-MVT collapse when `∂F/∂δ` is sign-definite on the active
   surface (`δ = β_i + cutMult α + β_j`, `δ = δ_len`, or `δ = |β_i - β_j|`) — splits ONLY `x` or `y`.
4. 3D Signed-MVT fallback with optimal balance-point anchor and early feasible refutation. -/
def boundaryStepBox (p : BoundaryIv) (boundRaw : Int) (b : Box3) : StepRes Box3 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then .ok
  else if b.z.hi < 0 || p.dMax.hi < b.x.lo || p.dMax.hi < b.y.lo then .ok
  else
    let bx : FixedIv := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
    let by_ : FixedIv := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
    match evalSBetaIv p bx, evalSBetaIv p by_ with
    | none, _ | _, none => .refute
    | some bi, some bj =>
      let dAngLo := bi.beta.lo + p.cutTermLo + bj.beta.lo
      let dAngHi := min piHi (bi.beta.hi + p.cutTermHi + bj.beta.hi)
      let dLoAng := if p.enforceLo then
        max 0 (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi))
      else 0
      let zLo0 := max b.z.lo dLoAng
      let zHi0 := min b.z.hi dAngHi
      if zHi0 < zLo0 then .ok
      else
        -- Check chord-length cap `r² ≤ lMaxSq` only if `d_hi` could exceed `d_len`.
        let sd2Hi := FixedIv.sin (FixedIv.point (cdivPos zHi0 2))
        let dsMax : Int := max (Int.ofNat (bi.s.hi - bj.s.lo).natAbs) (Int.ofNat (bj.s.hi - bi.s.lo).natAbs)
        let r2HiEst := (FixedIv.add (FixedIv.sq (FixedIv.point dsMax))
          (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul bi.s bj.s) (FixedIv.sq sd2Hi)))).hi
        let dLenRes : Option (Int × Int × Bool) :=
          if r2HiEst ≤ p.lMaxSq.lo then some (piHi, piHi, false)
          else
            match computeDLenBounds p bi bj with
            | none => none
            | some (dlLo, dlHi, _, smAct) => some (dlLo, dlHi, smAct)
        match dLenRes with
        | none => .ok
        | some (dLenLo, dLenHi, dLenSmooth) =>
          let zHi := min zHi0 dLenHi
          if zHi < zLo0 then .ok
          else
            let zIv : FixedIv := ⟨zLo0, zHi⟩
            let b' : Box3 := ⟨b.x, b.y, zIv⟩
            let (sd, cd) := FixedIv.sinCosIvFast zIv
            let sd2 := FixedIv.sin (FixedIv.divPosInt zIv 2)
            let sd2sq := FixedIv.sq sd2
            let ds := FixedIv.sub bi.s bj.s
            let r2 := FixedIv.add (FixedIv.sq ds)
              (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul bi.s bj.s) sd2sq))
            if p.lMaxSq.hi < r2.lo then .ok
            else
              let r2cl := FixedIv.clamp r2 0 p.lMaxSq.hi
              match FixedIv.sqrt (FixedIv.divPosInt r2cl 4) with
              | none => .split 2 b'
              | some ell =>
                let dxi := FixedIv.add ds (FixedIv.scaleInt 2 (FixedIv.mul bj.s sd2sq))
                let dxj := FixedIv.add (FixedIv.neg ds) (FixedIv.scaleInt 2 (FixedIv.mul bi.s sd2sq))
                let dyi := FixedIv.mul bj.s sd
                let dyj := FixedIv.mul bi.s sd
                let (branch, etaAng0) := evalEtaBranchFast dxi dxj dyi dyj r2
                let etaAng :=
                  if branch == 0 then
                    match diagEtaClampIv p bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                    | some clamped => clamped
                    | none => etaAng0
                  else etaAng0
                let nat1 := evalBoundaryObjFast p bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng false
                if nat1.hi ≤ boundRaw then .ok
                else
                  let nat2Ok :=
                    if 0 < p.le.lo then
                      (evalBoundaryObjFast p bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng true).hi ≤ boundRaw
                    else false
                  if nat2Ok then .ok
                  else if branch != 0 && 0 ≤ zIv.lo && zIv.hi ≤ piLo then
                    match FixedIv.sqrt r2 with
                    | none => .split 2 b'
                    | some rIv =>
                      match evalGrad3Iv p bi bj sd cd dxi dxj dyi dyj r2 rIv with
                      | none => .split 2 b'
                      | some (gxi, gxj, gd) =>
                        -- Case 1: 2D Upper Angle-Surface Chain-Rule Collapse (`δ = β_i + cutMult α + β_j`)
                        if 0 ≤ gd.lo && zIv.lo ≤ dAngLo && dAngHi ≤ zIv.hi && dAngHi ≤ piLo then
                          let tgx := FixedIv.add gxi (FixedIv.mul gd bi.dbdx)
                          let tgy := FixedIv.add gxj (FixedIv.mul gd bj.dbdx)
                          let ax := mvtAnchor bx tgx
                          let ay := mvtAnchor by_ tgy
                          let rx := mvtRem bx tgx ax
                          let ry := mvtRem by_ tgy ay
                          match evalSBetaPt p ax, evalSBetaPt p ay with
                          | some pti, some ptj =>
                            let dzA : FixedIv := ⟨pti.beta.lo + p.cutTermLo + ptj.beta.lo,
                                                  min piLo (pti.beta.hi + p.cutTermHi + ptj.beta.hi)⟩
                            match evalBoundaryAnchorIv p branch ax ay dzA with
                            | some (va, r2a) =>
                              if va.hi + rx + ry ≤ boundRaw then .ok
                              else if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
                                      r2a.hi ≤ p.lMaxSq.lo && dzA.hi ≤ piLo && boundRaw < va.lo then .refute
                              else
                                let scX := (bx.hi - bx.lo) * (tgx.absMax + S)
                                let scY := (by_.hi - by_.lo) * (tgy.absMax + S)
                                let splitAx := if scX ≥ scY then 0 else 1
                                .split splitAx b'
                            | none =>
                              let splitAx := if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1
                              .split splitAx b'
                          | _, _ => .split 0 b'
                        -- Case 2: 2D Upper Chord-Length-Surface Collapse (`r² = lMaxSq`)
                        else if 0 ≤ gd.lo && dLenSmooth && 0 < sd.lo && zIv.lo ≤ dLenLo && dLenHi ≤ zIv.hi then
                          let si2 := FixedIv.sq bi.s
                          let sj2 := FixedIv.sq bj.s
                          let denI := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul si2 bj.s) sd)
                          let denJ := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul sj2 bi.s) sd)
                          let numI := FixedIv.neg (FixedIv.add (FixedIv.sub si2 sj2) p.lMaxSq)
                          let numJ := FixedIv.neg (FixedIv.add (FixedIv.sub sj2 si2) p.lMaxSq)
                          match FixedIv.div numI denI, FixedIv.div numJ denJ with
                          | some ddi, some ddj =>
                            let tgx := FixedIv.add gxi (FixedIv.mul (FixedIv.mul gd ddi) bi.dsdx)
                            let tgy := FixedIv.add gxj (FixedIv.mul (FixedIv.mul gd ddj) bj.dsdx)
                            let ax := mvtAnchor bx tgx
                            let ay := mvtAnchor by_ tgy
                            let rx := mvtRem bx tgx ax
                            let ry := mvtRem by_ tgy ay
                            match evalSBetaPt p ax, evalSBetaPt p ay with
                            | some pti, some ptj =>
                              let cNum := FixedIv.sub (FixedIv.add (FixedIv.sq pti.s) (FixedIv.sq ptj.s)) p.lMaxSq
                              let cDen := FixedIv.scaleInt 2 (FixedIv.mul pti.s ptj.s)
                              match FixedIv.div cNum cDen with
                              | some cA =>
                                match FixedIv.acos (FixedIv.clampUnit cA) with
                                | some dzA =>
                                  match evalBoundaryAnchorIv p branch ax ay dzA with
                                  | some (va, _) =>
                                    if va.hi + rx + ry ≤ boundRaw then .ok
                                    else if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
                                            cA.hi < S && -S < cA.lo &&
                                            dzA.hi ≤ pti.beta.lo + p.cutTermLo + ptj.beta.lo &&
                                            (!p.enforceLo || max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo) ≤ dzA.lo) &&
                                            boundRaw < va.lo then .refute
                                    else
                                      let scX := (bx.hi - bx.lo) * (tgx.absMax + S)
                                      let scY := (by_.hi - by_.lo) * (tgy.absMax + S)
                                      let splitAx := if scX ≥ scY then 0 else 1
                                      .split splitAx b'
                                  | none =>
                                    let splitAx := if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1
                                    .split splitAx b'
                                | none => .split 0 b'
                              | none => .split 0 b'
                            | _, _ => .split 0 b'
                          | _, _ => .split 0 b'
                        -- Case 3: 2D Lower Angle-Surface Collapse (`δ = |β_i - β_j|`, `enforceLo`)
                        else if p.enforceLo && gd.hi ≤ 0 &&
                                ((by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo)) ||
                                 (bx.hi ≤ by_.lo && (by_.hi ≤ p.dMax.lo || bi.beta.hi ≤ bj.beta.lo))) &&
                                zIv.lo ≤ dLoAng && (max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo)) ≤ zIv.hi then
                          let sgn : Int := if by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo) then 1 else -1
                          let tgx := FixedIv.add gxi (FixedIv.scaleInt sgn (FixedIv.mul gd bi.dbdx))
                          let tgy := FixedIv.add gxj (FixedIv.scaleInt (-sgn) (FixedIv.mul gd bj.dbdx))
                          let ax := mvtAnchor bx tgx
                          let ay := mvtAnchor by_ tgy
                          let rx := mvtRem bx tgx ax
                          let ry := mvtRem by_ tgy ay
                          match evalSBetaPt p ax, evalSBetaPt p ay with
                          | some pti, some ptj =>
                            let dzA := FixedIv.clampNonneg
                              (if sgn > 0 then FixedIv.sub pti.beta ptj.beta else FixedIv.sub ptj.beta pti.beta)
                            match evalBoundaryAnchorIv p branch ax ay dzA with
                            | some (va, r2a) =>
                              if va.hi + rx + ry ≤ boundRaw then .ok
                              else if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
                                      r2a.hi ≤ p.lMaxSq.lo && boundRaw < va.lo then .refute
                              else
                                let scX := (bx.hi - bx.lo) * (tgx.absMax + S)
                                let scY := (by_.hi - by_.lo) * (tgy.absMax + S)
                                let splitAx := if scX ≥ scY then 0 else 1
                                .split splitAx b'
                            | none =>
                              let splitAx := if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1
                              .split splitAx b'
                          | _, _ => .split 0 b'
                        -- Case 4: General 3D Signed-MVT
                        else
                          let ax := mvtAnchor bx gxi
                          let ay := mvtAnchor by_ gxj
                          let az := mvtAnchor zIv gd
                          let rx := mvtRem bx gxi ax
                          let ry := mvtRem by_ gxj ay
                          let rz := mvtRem zIv gd az
                          match evalBoundaryAnchorIv p branch ax ay (FixedIv.point az) with
                          | some (va, r2a) =>
                            if va.hi + rx + ry + rz ≤ boundRaw then .ok
                            else
                              -- Strict feasibility check for early refutation
                              let refuted :=
                                if 0 ≤ ax && ax ≤ p.dMax.lo && 0 ≤ ay && ay ≤ p.dMax.lo &&
                                   0 ≤ az && az ≤ piLo && r2a.hi ≤ p.lMaxSq.lo && boundRaw < va.lo then
                                  match evalSBetaPt p ax, evalSBetaPt p ay with
                                  | some pti, some ptj =>
                                    let dHiF := pti.beta.lo + p.cutTermLo + ptj.beta.lo
                                    let dLoF := if p.enforceLo then
                                      max 0 (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
                                    else 0
                                    dLoF ≤ az && az ≤ dHiF
                                  | _, _ => false
                                else false
                              if refuted then .refute
                              else
                                let scX := (bx.hi - bx.lo) * (gxi.absMax + S)
                                let scY := (by_.hi - by_.lo) * (gxj.absMax + S)
                                let scZ := (zIv.hi - zIv.lo) * (gd.absMax + S)
                                let splitAx :=
                                  if scX ≥ scY && scX ≥ scZ then 0
                                  else if scY ≥ scZ then 1 else 2
                                .split splitAx b'
                          | none =>
                            let wx := bx.hi - bx.lo
                            let wy := by_.hi - by_.lo
                            let wz := zIv.hi - zIv.lo
                            let splitAx := if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2
                            .split splitAx b'
                  else
                    let wx := b'.x.hi - b'.x.lo
                    let wy := b'.y.hi - b'.y.lo
                    let wz := b'.z.hi - b'.z.lo
                    let splitAx := if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2
                    .split splitAx b'

def boundaryLeafCheck (p : BoundaryIv) (boundRaw : Int) (b : Box3) : Bool :=
  match boundaryStepBox p boundRaw b with
  | .ok => true
  | _ => false

def boundaryRootBox (p : BoundaryIv) : Box3 :=
  let dCap := min piHi ((2 + Int.ofNat p.cutMult) * p.alpha.hi)
  ⟨⟨0, p.dMaxGrid⟩, ⟨0, p.dMaxGrid⟩, ⟨0, dCap⟩⟩

@[noinline] def checkBoundaryTree (sp : BoundarySpec) (boundRaw : Int) (t : BoxTree 3) : Bool :=
  match sp.toIv with
  | none => false
  | some p => checkBoundaryDiag sp p boundRaw && checkTree3 (boundaryLeafCheck p boundRaw) t (boundaryRootBox p)

@[noinline] def autoCheckBoundaryBudget64 (p : BoundaryIv) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  worklist3Aux (boundaryStepBox p boundRaw) maxBoxes [(maxDepth, boundaryRootBox p)]


/-! ### Face Capacity Oracle `H_f` (Precomputed Coarse Mesh + Signed-MVT Guided B&B) -/

structure FaceSpec where
  p0 : Rat
  p1 : Rat
  p2 : Rat
  l0 : Rat
  l1 : Rat
  l2 : Rat
  m0 : Rat
  m1 : Rat
  m2 : Rat
  ordered : Bool

structure FaceIv where
  p0 : FixedIv
  p1 : FixedIv
  p2 : FixedIv
  dp0 : FixedIv
  dp1 : FixedIv
  p2Pi : FixedIv
  l0 : FixedIv
  l1 : FixedIv
  l2 : FixedIv
  m0 : FixedIv
  m1 : FixedIv
  m2 : FixedIv
  ordered : Bool
  noInt : Bool
  cMaxHi : Int

/-- Rotate `(0, 1, 2)` when `!ordered` so `p2 = max(p0, p1, p2)`, putting the `p_max` corner at `(0, 0, π)`. -/
def canonicalizeFaceSpec (sp : FaceSpec) : FaceSpec :=
  if sp.ordered then sp
  else if ratLe sp.p0 sp.p2 && ratLe sp.p1 sp.p2 then sp
  else if ratLe sp.p1 sp.p0 then
    -- move slot 0 -> slot 2: (1, 2, 0)
    { p0 := sp.p1, p1 := sp.p2, p2 := sp.p0
      l0 := sp.l1, l1 := sp.l2, l2 := sp.l0
      m0 := sp.m1, m1 := sp.m2, m2 := sp.m0, ordered := false }
  else
    -- move slot 1 -> slot 2: (2, 0, 1)
    { p0 := sp.p2, p1 := sp.p0, p2 := sp.p1
      l0 := sp.l2, l1 := sp.l0, l2 := sp.l1
      m0 := sp.m2, m1 := sp.m0, m2 := sp.m1, ordered := false }

def FaceSpec.toIv (sp0 : FaceSpec) : FaceIv :=
  let sp := canonicalizeFaceSpec sp0
  let p0Iv := FixedIv.ofRat sp.p0
  let p1Iv := FixedIv.ofRat sp.p1
  let p2Iv := FixedIv.ofRat sp.p2
  let p2Pi := FixedIv.mulRatPi sp.p2
  let cMaxHi :=
    if sp.ordered then
      let p12 := mkRat (sp.p1.num * Int.ofNat sp.p2.den + sp.p2.num * Int.ofNat sp.p1.den) (2 * sp.p1.den * sp.p2.den)
      let p012 := mkRat
        (sp.p0.num * Int.ofNat (sp.p1.den * sp.p2.den) +
         sp.p1.num * Int.ofNat (sp.p0.den * sp.p2.den) +
         sp.p2.num * Int.ofNat (sp.p0.den * sp.p1.den))
        (3 * sp.p0.den * sp.p1.den * sp.p2.den)
      max p2Pi.hi (max (FixedIv.mulRatPi p12).hi (FixedIv.mulRatPi p012).hi)
    else
      p2Pi.hi
  { p0 := p0Iv, p1 := p1Iv, p2 := p2Iv
    dp0 := FixedIv.ofRat (Rat.sub sp.p0 sp.p2)
    dp1 := FixedIv.ofRat (Rat.sub sp.p1 sp.p2)
    p2Pi := p2Pi
    l0 := FixedIv.ofRat sp.l0, l1 := FixedIv.ofRat sp.l1, l2 := FixedIv.ofRat sp.l2
    m0 := FixedIv.ofRat sp.m0, m1 := FixedIv.ofRat sp.m1, m2 := FixedIv.ofRat sp.m2
    ordered := sp.ordered
    noInt := sp.m0.num ≤ 0 && sp.m1.num ≤ 0 && sp.m2.num ≤ 0
    cMaxHi := cMaxHi }

/-- Precomputed trig data for a single 2D coarse triangle-mesh cell (`0` trig calls per query!). -/
structure FaceCell where
  box : Box2
  s0 : FixedIv
  s1 : FixedIv
  s2 : FixedIv
  s0sq : FixedIv
  s1sq : FixedIv
  s2sq : FixedIv
  area2 : FixedIv
  s2f : FixedIv
  s2fsq : FixedIv
  area2f : FixedIv
  c2_0 : FixedIv
  s2_0 : FixedIv
  c1_0 : FixedIv
  c2_1 : FixedIv
  s2_1 : FixedIv
  c1_1 : FixedIv
  c2_2 : FixedIv
  s2_2 : FixedIv
  c1_2 : FixedIv
  deriving Inhabited

def mkFaceCell (b : Box2) : FaceCell :=
  let t2Full := FixedIv.sub FixedIv.pi (FixedIv.add b.x b.y)
  let t2Iv := FixedIv.clamp t2Full 0 piHi
  let (s0Raw, c1_0) := FixedIv.sinCosIvFast b.x
  let (s1Raw, c1_1) := FixedIv.sinCosIvFast b.y
  let s0 := FixedIv.clampNonneg s0Raw
  let s1 := FixedIv.clampNonneg s1Raw
  let s2 := FixedIv.clampNonneg (FixedIv.sin t2Iv)
  let (s2f, c1_2) := FixedIv.sinCosIvFast t2Full
  let (s2_0, c2_0) := FixedIv.sinCosIvFast (FixedIv.scaleInt 2 b.x)
  let (s2_1, c2_1) := FixedIv.sinCosIvFast (FixedIv.scaleInt 2 b.y)
  let (s2_2, c2_2) := FixedIv.sinCosIvFast (FixedIv.scaleInt 2 t2Full)
  let s0sq := FixedIv.sq s0
  let s1sq := FixedIv.sq s1
  let s2sq := FixedIv.sq s2
  let s2fsq := FixedIv.sq s2f
  let area2 := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul s0 s1) s2)
  let area2f := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul s0 s1) s2f)
  { box := b, s0, s1, s2, s0sq, s1sq, s2sq, area2, s2f, s2fsq, area2f
    c2_0, s2_0, c1_0, c2_1, s2_1, c1_1, c2_2, s2_2, c1_2 }

/-- Exact multiple-of-8 upper bound on `π` so 8×8 triangle mesh `i + j < 8` has 0-ULP gaps. -/
def piGrid8 : Int := piHi + (8 - piHi % 8)

def buildFaceGridRow (n i : Nat) : Nat → Array FaceCell → Array FaceCell
  | 0, acc => acc
  | rem + 1, acc =>
    let j := n - rem - 1
    if i + j < n then
      let step := fdivPos piGrid8 (Int.ofNat n)
      let x0 := Int.ofNat i * step
      let x1 := min piHi (Int.ofNat (i + 1) * step)
      let y0 := Int.ofNat j * step
      let y1 := min piHi (Int.ofNat (j + 1) * step)
      let x1' := min x1 (piHi - y0)
      let y1' := min y1 (piHi - x0)
      let acc' := if x0 ≤ x1' && y0 ≤ y1' then acc.push (mkFaceCell ⟨⟨x0, x1'⟩, ⟨y0, y1'⟩⟩) else acc
      buildFaceGridRow n i rem acc'
    else
      buildFaceGridRow n i rem acc

def buildFaceGridCols (n : Nat) : Nat → Array FaceCell → Array FaceCell
  | 0, acc => acc
  | rem + 1, acc =>
    let i := n - rem - 1
    let acc' := buildFaceGridRow n i n acc
    buildFaceGridCols n rem acc'

/-- Precomputed 8×8 canonical triangle mesh (`36` cells covering `t0, t1 ≥ 0, t0 + t1 ≤ π`). -/
def faceCoarseGrid : Array FaceCell :=
  buildFaceGridCols 8 8 (Array.emptyWithCapacity 36)

/-- Dependency-free point evaluation of `(c, a, b)` at exact `(ax, ay)`. -/
def evalFacePtCAB (p : FaceIv) (ax ay : Int) : FixedIv × FixedIv × FixedIv :=
  let cIv := FixedIv.add p.p2Pi
    (FixedIv.add (FixedIv.mul p.dp0 (FixedIv.point ax)) (FixedIv.mul p.dp1 (FixedIv.point ay)))
  let t2 := FixedIv.sub FixedIv.pi (FixedIv.point (ax + ay))
  let s0 := (FixedIv.sinCosPtFast ax).1
  let s1 := (FixedIv.sinCosPtFast ay).1
  let s2 := FixedIv.sin t2
  let areaIv := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul s0 s1) s2)
  let aIv := FixedIv.add
    (FixedIv.add (FixedIv.add areaIv (FixedIv.mul p.l0 (FixedIv.sq s0)))
      (FixedIv.mul p.l1 (FixedIv.sq s1)))
    (FixedIv.mul p.l2 (FixedIv.sq s2))
  let bIv := FixedIv.add
    (FixedIv.add (FixedIv.mul p.m0 s0) (FixedIv.mul p.m1 s1))
    (FixedIv.mul p.m2 s2)
  (cIv, aIv, bIv)

def evalFaceCoeffsIv (p : FaceIv) (t0Iv t1Iv t2Iv : FixedIv) :
    FixedIv × FixedIv × FixedIv :=
  let s0 := FixedIv.sin t0Iv
  let s1 := FixedIv.sin t1Iv
  let s2 := FixedIv.sin t2Iv
  let cIv := FixedIv.add p.p2Pi
    (FixedIv.add (FixedIv.mul p.dp0 t0Iv) (FixedIv.mul p.dp1 t1Iv))
  let areaIv := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul s0 s1) s2)
  let aIv := FixedIv.add
    (FixedIv.add (FixedIv.add areaIv (FixedIv.mul p.l0 (FixedIv.sq s0)))
      (FixedIv.mul p.l1 (FixedIv.sq s1)))
    (FixedIv.mul p.l2 (FixedIv.sq s2))
  let bIv := FixedIv.add
    (FixedIv.add (FixedIv.mul p.m0 s0) (FixedIv.mul p.m1 s1))
    (FixedIv.mul p.m2 s2)
  (cIv, aIv, bIv)

@[inline] def faceGradCompFromTrig (pk lk mk rhoIv rho2Iv c2 s2 c1 : FixedIv) : FixedIv :=
  let da := FixedIv.add c2 (FixedIv.mul lk s2)
  let db := FixedIv.mul mk c1
  FixedIv.add (FixedIv.add pk (FixedIv.mul rho2Iv da)) (FixedIv.mul rhoIv db)

def faceGradCompIv (pk lk mk rhoIv rho2Iv thIv : FixedIv) : FixedIv :=
  let (s2, c2) := FixedIv.sinCosIvFast (FixedIv.scaleInt 2 thIv)
  let c1 := FixedIv.cos thIv
  faceGradCompFromTrig pk lk mk rhoIv rho2Iv c2 s2 c1

/-- Core check given precomputed or freshly evaluated trig data on box `b` (assumes `ρ = 0` already checked!). -/
def faceStepWithTrig (p : FaceIv) (boundRaw : Int) (b : Box2)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : FixedIv) : StepRes Box2 :=
  let cIv := FixedIv.add p.p2Pi (FixedIv.add (FixedIv.mul p.dp0 b.x) (FixedIv.mul p.dp1 b.y))
  let aIv := FixedIv.add
    (FixedIv.add (FixedIv.add area2 (FixedIv.mul p.l0 s0sq)) (FixedIv.mul p.l1 s1sq))
    (FixedIv.mul p.l2 s2sq)
  let bIv0 := FixedIv.add (FixedIv.add (FixedIv.mul p.m0 s0) (FixedIv.mul p.m1 s1)) (FixedIv.mul p.m2 s2)
  let bF2 := FixedIv.add (FixedIv.mul (FixedIv.add p.m0 (FixedIv.mul p.m2 c1_1)) s0)
    (FixedIv.mul (FixedIv.add p.m1 (FixedIv.mul p.m2 c1_0)) s1)
  let bF1 := FixedIv.add (FixedIv.mul (FixedIv.add p.m0 (FixedIv.mul p.m1 c1_2)) s0)
    (FixedIv.mul (FixedIv.add p.m2 (FixedIv.mul p.m1 c1_0)) s2)
  let bF0 := FixedIv.add (FixedIv.mul (FixedIv.add p.m1 (FixedIv.mul p.m0 c1_2)) s1)
    (FixedIv.mul (FixedIv.add p.m2 (FixedIv.mul p.m0 c1_1)) s2)
  let bIv := FixedIv.inter (FixedIv.inter bIv0 bF2) (FixedIv.inter bF1 bF0)
  let natHi := cIv.hi + quadMax01UpperIv aIv bIv
  if natHi ≤ boundRaw then .ok
  else
    -- Factored derivative components: ∂H_f/∂t_k = dp_k + ρ² da_k + ρ db_k
    let da0 := FixedIv.add c2_0 (FixedIv.mul p.l0 s2_0)
    let da1 := FixedIv.add c2_1 (FixedIv.mul p.l1 s2_1)
    let da2 := FixedIv.add c2_2 (FixedIv.mul p.l2 s2_2)
    let daX := FixedIv.sub da0 da2
    let daY := FixedIv.sub da1 da2
    let db0 := FixedIv.mul p.m0 c1_0
    let db1 := FixedIv.mul p.m1 c1_1
    let db2 := FixedIv.mul p.m2 c1_2
    let dbX := FixedIv.sub db0 db2
    let dbY := FixedIv.sub db1 db2
    let atCorner0Pi := b.x.lo == 0 && piHi ≤ b.y.hi && p.dp1.lo == 0 && p.dp1.hi == 0
    let atCornerPi0 := piHi ≤ b.x.hi && b.y.lo == 0 && p.dp0.lo == 0 && p.dp0.hi == 0
    -- Branch ρ = 1 via Signed-MVT
    let gx1 := FixedIv.add p.dp0 (FixedIv.add daX dbX)
    let gy1 := FixedIv.add p.dp1 (FixedIv.add daY dbY)
    let g101 := FixedIv.add (FixedIv.sub p.dp0 p.dp1) (FixedIv.add (FixedIv.sub da0 da1) (FixedIv.sub db0 db1))
    let corner1Ok :=
      (atCorner0Pi && g101.hi ≤ 0 && 0 ≤ gy1.lo) ||
      (atCornerPi0 && 0 ≤ g101.lo && 0 ≤ gx1.lo)
    let ax1 := mvtAnchor b.x gx1
    let ay1 := mvtAnchor b.y gy1
    let rx1 := mvtRem b.x gx1 ax1
    let ry1 := mvtRem b.y gy1 ay1
    let atExactCorner (ax ay rx ry : Int) : Bool :=
      rx == 0 && ry == 0 &&
      ((ax == 0 && ay == 0) ||
       (ax == 0 && piHi ≤ ay && p.dp1.lo == 0 && p.dp1.hi == 0) ||
       (piHi ≤ ax && ay == 0 && p.dp0.lo == 0 && p.dp0.hi == 0))
    let rho1Res : UInt8 :=
      if corner1Ok || atExactCorner ax1 ay1 rx1 ry1 then 0
      else
        let (ca1, aa1, ba1) := evalFacePtCAB p ax1 ay1
        let v1a := FixedIv.add (FixedIv.add ca1 aa1) ba1
        if v1a.hi + rx1 + ry1 ≤ boundRaw then 0
        else
          let feas1 := 0 ≤ ax1 && 0 ≤ ay1 && ax1 + ay1 ≤ piLo &&
                       (!p.ordered || (ax1 ≤ ay1 && ax1 + 2 * ay1 ≤ piLo))
          if feas1 && boundRaw < v1a.lo then 1 else 2
    if rho1Res == 1 then .refute
    else if rho1Res == 2 then
      let scX := (b.x.hi - b.x.lo) * (gx1.absMax + S)
      let scY := (b.y.hi - b.y.lo) * (gy1.absMax + S)
      let ax := if scX ≥ scY then 0 else 1
      .split ax b
    else
      -- Check interior branch ρ* ∈ (0, 1) via Factored Uniform-ρ Signed-MVT
      let needInt := !p.noInt && aIv.lo < 0 && 0 < bIv.hi &&
                     (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0
      if !needInt then .ok
      else
        let algCap := min (-aIv.lo) (cdivPos bIv.hi 2)
        if cIv.hi + algCap ≤ boundRaw then .ok
        else
          let aFull := FixedIv.add
            (FixedIv.add (FixedIv.add area2f (FixedIv.mul p.l0 s0sq)) (FixedIv.mul p.l1 s1sq))
            (FixedIv.mul p.l2 s2fsq)
          let bFull := FixedIv.add (FixedIv.add (FixedIv.mul p.m0 s0) (FixedIv.mul p.m1 s1))
            (FixedIv.mul p.m2 s2f)
          let rhoBox : FixedIv :=
            if aFull.hi < 0 then
              match FixedIv.div (FixedIv.neg bFull) (FixedIv.scaleInt 2 aFull) with
              | some r => FixedIv.clamp r 0 S
              | none => ⟨0, S⟩
            else ⟨0, S⟩
          let rho2Box := FixedIv.sq rhoBox
          let gxi := FixedIv.add p.dp0 (FixedIv.add (FixedIv.mul rho2Box daX) (FixedIv.mul rhoBox dbX))
          let gyi := FixedIv.add p.dp1 (FixedIv.add (FixedIv.mul rho2Box daY) (FixedIv.mul rhoBox dbY))
          let gi01 := FixedIv.add (FixedIv.sub p.dp0 p.dp1)
            (FixedIv.add (FixedIv.mul rho2Box (FixedIv.sub da0 da1)) (FixedIv.mul rhoBox (FixedIv.sub db0 db1)))
          let cornerIOk :=
            (atCorner0Pi && gi01.hi ≤ 0 && 0 ≤ gyi.lo) ||
            (atCornerPi0 && 0 ≤ gi01.lo && 0 ≤ gxi.lo)
          let axi := mvtAnchor b.x gxi
          let ayi := mvtAnchor b.y gyi
          let rxi := mvtRem b.x gxi axi
          let ryi := mvtRem b.y gyi ayi
          if cornerIOk || atExactCorner axi ayi rxi ryi then .ok
          else
            let (cai, aai, bai) := evalFacePtCAB p axi ayi
            if cai.hi + quadMax01UpperIv aai bai + rxi + ryi ≤ boundRaw then .ok
            else
              let feasInt := 0 ≤ axi && 0 ≤ ayi && axi + ayi ≤ piLo &&
                             (!p.ordered || (axi ≤ ayi && axi + 2 * ayi ≤ piLo)) &&
                             aai.hi < 0 && 0 ≤ bai.lo &&
                             (FixedIv.add bai (FixedIv.scaleInt 2 aai)).hi ≤ 0
              let refuted :=
                if feasInt then
                  match FixedIv.div (FixedIv.sq bai) (FixedIv.scaleInt 4 aai) with
                  | some qt => boundRaw < (FixedIv.sub cai qt).lo
                  | none => false
                else false
              if refuted then .refute
              else
                let scX := (b.x.hi - b.x.lo) * (gxi.absMax + S)
                let scY := (b.y.hi - b.y.lo) * (gyi.absMax + S)
                let ax := if scX ≥ scY then 0 else 1
                .split ax b

/-- Adaptive 2D box step for `H_f` (with triangular domain tightening). -/
def faceStepBox (p : FaceIv) (boundRaw : Int) (b : Box2) : StepRes Box2 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo then .ok
  else
    let x0 := max 0 b.x.lo
    let y0 := max 0 b.y.lo
    let x1 := min b.x.hi (piHi - y0)
    let y1 := min b.y.hi (piHi - x0)
    if x1 < x0 || y1 < y0 then .ok
    else if p.ordered && (y1 < x0 || piHi < x0 + 2 * y0) then .ok
    else
      let (x0', x1', y0', y1') :=
        if p.ordered then
          let y0a := max y0 x0
          let x1a := min x1 (min y1 (piHi - 2 * y0a))
          let y1a := min y1 (cdivPos (piHi - x0) 2)
          (x0, x1a, y0a, y1a)
        else (x0, x1, y0, y1)
      if x1' < x0' || y1' < y0' then .ok
      else
        let b' : Box2 := ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩
        let t2Full := FixedIv.sub FixedIv.pi (FixedIv.add b'.x b'.y)
        let t2Iv := FixedIv.clamp t2Full 0 piHi
        let (s0Raw, c1_0) := FixedIv.sinCosIvFast b'.x
        let (s1Raw, c1_1) := FixedIv.sinCosIvFast b'.y
        let s0 := FixedIv.clampNonneg s0Raw
        let s1 := FixedIv.clampNonneg s1Raw
        let s2 := FixedIv.clampNonneg (FixedIv.sin t2Iv)
        let s0sq := FixedIv.sq s0
        let s1sq := FixedIv.sq s1
        let s2sq := FixedIv.sq s2
        let area2 := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul s0 s1) s2)
        -- Quick nat check BEFORE computing 2θ trig.
        let cIv := FixedIv.add p.p2Pi (FixedIv.add (FixedIv.mul p.dp0 b'.x) (FixedIv.mul p.dp1 b'.y))
        let aIv := FixedIv.add
          (FixedIv.add (FixedIv.add area2 (FixedIv.mul p.l0 s0sq)) (FixedIv.mul p.l1 s1sq))
          (FixedIv.mul p.l2 s2sq)
        let bIv0 := FixedIv.add (FixedIv.add (FixedIv.mul p.m0 s0) (FixedIv.mul p.m1 s1)) (FixedIv.mul p.m2 s2)
        let bF2 := FixedIv.add (FixedIv.mul (FixedIv.add p.m0 (FixedIv.mul p.m2 c1_1)) s0)
          (FixedIv.mul (FixedIv.add p.m1 (FixedIv.mul p.m2 c1_0)) s1)
        let bIv := FixedIv.inter bIv0 bF2
        if cIv.hi + quadMax01UpperIv aIv bIv ≤ boundRaw then .ok
        else
          let (s2f, c1_2) := FixedIv.sinCosIvFast t2Full
          let (s2_0, c2_0) := FixedIv.sinCosIvFast (FixedIv.scaleInt 2 b'.x)
          let (s2_1, c2_1) := FixedIv.sinCosIvFast (FixedIv.scaleInt 2 b'.y)
          let (s2_2, c2_2) := FixedIv.sinCosIvFast (FixedIv.scaleInt 2 t2Full)
          let s2fsq := FixedIv.sq s2f
          let area2f := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.mul s0 s1) s2f)
          faceStepWithTrig p boundRaw b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
            c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2

def faceCoarseSweepAux (p : FaceIv) (boundRaw : Int) (maxDepth maxBoxes : Nat)
    (i : Nat) : Bool :=
  if h : i < faceCoarseGrid.size then
    let c := faceCoarseGrid[i]
    let skip := p.ordered && (c.box.y.hi < c.box.x.lo || piHi < c.box.x.lo + 2 * c.box.y.lo)
    if skip then
      faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
    else
      -- Fast ZERO-trig coarse nat check first.
      let cIv := FixedIv.add p.p2Pi (FixedIv.add (FixedIv.mul p.dp0 c.box.x) (FixedIv.mul p.dp1 c.box.y))
      let aIv := FixedIv.add
        (FixedIv.add (FixedIv.add c.area2 (FixedIv.mul p.l0 c.s0sq)) (FixedIv.mul p.l1 c.s1sq))
        (FixedIv.mul p.l2 c.s2sq)
      let bIv := FixedIv.add (FixedIv.add (FixedIv.mul p.m0 c.s0) (FixedIv.mul p.m1 c.s1)) (FixedIv.mul p.m2 c.s2)
      if cIv.hi + quadMax01UpperIv aIv bIv ≤ boundRaw then
        faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
      else
        match faceStepWithTrig p boundRaw c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2
                c.s2f c.s2fsq c.area2f c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
        | .ok => faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
        | .refute => false
        | .split ax b' =>
          let (b1, b2) := if ax == 0 then
            let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
          else
            let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
          if worklist2Aux (faceStepBox p boundRaw) maxBoxes [(maxDepth, b1), (maxDepth, b2)] then
            faceCoarseSweepAux p boundRaw maxDepth maxBoxes (i + 1)
          else false
  else true
termination_by faceCoarseGrid.size - i

def faceLeafCheck (p : FaceIv) (boundRaw : Int) (b : Box2) : Bool :=
  if boundRaw < p.cMaxHi then false
  else
    match faceStepBox p boundRaw b with
    | .ok => true
    | _ => false

def faceRootBox (ordered : Bool) : Box2 :=
  if ordered then ⟨⟨0, cdivPos piHi 3⟩, ⟨0, cdivPos piHi 2⟩⟩ else ⟨⟨0, piHi⟩, ⟨0, piHi⟩⟩

@[noinline] def checkFaceTree (sp : FaceSpec) (boundRaw : Int) (t : BoxTree 2) : Bool :=
  checkTree2 (faceLeafCheck sp.toIv boundRaw) t (faceRootBox sp.ordered)

@[noinline] def autoCheckFaceBudget64 (p : FaceIv) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  faceCoarseSweepAux p boundRaw maxDepth maxBoxes 0


/-! ### Virtual Leaf Pad Triangle Oracle `T_pad` (`a = 1`, CCW & CW) -/

structure PadSpec where
  pP : Rat
  pA : Rat
  pD : Rat
  lxAD : Rat
  leAD : Rat
  lxD : Rat
  leD : Rat
  lxA : Rat
  leA : Rat
  ccw : Bool

structure PadIv where
  cConst : FixedIv
  cConst2 : FixedIv
  cTheta : FixedIv
  cTheta2 : FixedIv
  cThetaA : FixedIv
  cThetaD : FixedIv
  lxAD : FixedIv
  leAD : FixedIv
  lxD : FixedIv
  leD : FixedIv
  lxA : FixedIv
  leA : FixedIv
  areaSgn : Int

def PadSpec.toIv (sp : PadSpec) : PadIv :=
  -- Form 1: cConst + cTheta * th + cThetaA * thA
  -- Form 2 (thA = pi - th - thD): (cConst + cThetaA*pi) + (cTheta - cThetaA)*th - cThetaA*thD
  let cConstQ := if sp.ccw then sp.pD else Rat.sub (Rat.mul (Rat.ofInt 2) sp.pP) sp.pD
  let cThetaQ := if sp.ccw then Rat.sub sp.pP sp.pD else Rat.sub sp.pD sp.pP
  let cThetaAQ := if sp.ccw then Rat.sub sp.pA sp.pD else Rat.sub sp.pD sp.pA
  let cConst2Q := Rat.add cConstQ cThetaAQ
  let cTheta2Q := Rat.sub cThetaQ cThetaAQ
  { cConst := FixedIv.mulRatPi cConstQ
    cConst2 := FixedIv.mulRatPi cConst2Q
    cTheta := FixedIv.ofRat cThetaQ
    cTheta2 := FixedIv.ofRat cTheta2Q
    cThetaA := FixedIv.ofRat cThetaAQ
    cThetaD := FixedIv.ofRat (ratNeg cThetaAQ)
    lxAD := FixedIv.ofRat sp.lxAD
    leAD := FixedIv.ofRat sp.leAD
    lxD := FixedIv.ofRat sp.lxD
    leD := FixedIv.ofRat sp.leD
    lxA := FixedIv.ofRat sp.lxA
    leA := FixedIv.ofRat sp.leA
    areaSgn := if sp.ccw then 2 else -2 }

def evalPadObjFast (p : PadIv) (uIv vIv thIv wIv : FixedIv) (branch : Nat) (thAng : FixedIv) : FixedIv :=
  let scIv := FixedIv.sincIv thIv
  let areaCoeff := FixedIv.scaleInt p.areaSgn (FixedIv.mul (FixedIv.mul uIv vIv) scIv)
  let angPlusArea :=
    if branch == 2 then
      FixedIv.add
        (FixedIv.add p.cConst2 (FixedIv.mul (FixedIv.add p.cTheta2 areaCoeff) thIv))
        (FixedIv.mul p.cThetaD thAng)
    else
      FixedIv.add
        (FixedIv.add p.cConst (FixedIv.mul (FixedIv.add p.cTheta areaCoeff) thIv))
        (FixedIv.mul p.cThetaA thAng)
  let eAD := FixedIv.quadRange p.lxAD p.leAD wIv
  let eD := FixedIv.quadRange p.lxD p.leD vIv
  let eA := FixedIv.quadRange p.lxA p.leA uIv
  FixedIv.add angPlusArea (FixedIv.add (FixedIv.add eAD eD) eA)

def evalPadObjPoint (p : PadIv) (uIv vIv thIv st wIv : FixedIv) (branch : Nat) (thAng : FixedIv) : FixedIv :=
  let area := FixedIv.scaleInt p.areaSgn (FixedIv.mul (FixedIv.mul uIv vIv) st)
  let ang :=
    if branch == 2 then
      FixedIv.add (FixedIv.add p.cConst2 (FixedIv.mul p.cTheta2 thIv)) (FixedIv.mul p.cThetaD thAng)
    else
      FixedIv.add (FixedIv.add p.cConst (FixedIv.mul p.cTheta thIv)) (FixedIv.mul p.cThetaA thAng)
  let eAD := FixedIv.quadRange p.lxAD p.leAD wIv
  let eD := FixedIv.quadRange p.lxD p.leD vIv
  let eA := FixedIv.quadRange p.lxA p.leA uIv
  FixedIv.add (FixedIv.add area ang) (FixedIv.add (FixedIv.add eAD eD) eA)

def evalPadGrad3Iv (p : PadIv) (uIv vIv st ct dxA dxD dyA dyD w2Iv wIv : FixedIv) :
    Option (FixedIv × FixedIv × FixedIv) :=
  match FixedIv.inv w2Iv, FixedIv.inv wIv with
  | some invW2, some invW =>
    let dthADu := FixedIv.inter (FixedIv.mul (FixedIv.neg dyA) invW2) ⟨-invW.hi, 0⟩
    let dthADv := FixedIv.inter (FixedIv.mul dyD invW2) ⟨0, invW.hi⟩
    let vOverW := FixedIv.mul vIv invW
    let dthADt := FixedIv.inter (FixedIv.mul (FixedIv.neg (FixedIv.mul vIv dxD)) invW2)
      ⟨-vOverW.hi, vOverW.hi⟩
    let dxACl := FixedIv.inter dxA ⟨-wIv.hi, wIv.hi⟩
    let dxDCl := FixedIv.inter dxD ⟨-wIv.hi, wIv.hi⟩
    let xAOverW := FixedIv.inter (FixedIv.mul dxA invW) ⟨-S, S⟩
    let xDOverW := FixedIv.inter (FixedIv.mul dxD invW) ⟨-S, S⟩
    let gu := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (FixedIv.mul vIv st))
          (FixedIv.mul p.cThetaA dthADu))
        (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 p.lxAD) dxACl) (FixedIv.mul p.leAD xAOverW)))
      (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 p.lxA) uIv) p.leA)
    let gv := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (FixedIv.mul uIv st))
          (FixedIv.mul p.cThetaA dthADv))
        (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 p.lxAD) dxDCl) (FixedIv.mul p.leAD xDOverW)))
      (FixedIv.add (FixedIv.mul (FixedIv.scaleInt 2 p.lxD) vIv) p.leD)
    let uv := FixedIv.mul uIv vIv
    let coeffW := FixedIv.add (FixedIv.scaleInt 2 p.lxAD) (FixedIv.mul p.leAD invW)
    let gt := FixedIv.add
      (FixedIv.add
        (FixedIv.add (FixedIv.scaleInt p.areaSgn (FixedIv.mul uv ct)) p.cTheta)
        (FixedIv.mul p.cThetaA dthADt))
      (FixedIv.mul coeffW (FixedIv.mul uv st))
    some (gu, gv, gt)
  | _, _ => none

def evalPadAnchorIv (p : PadIv) (branch : Nat) (au av at_ : Int) : Option FixedIv :=
  let uIv := FixedIv.point au
  let vIv := FixedIv.point av
  let thIv := FixedIv.point at_
  let st := (FixedIv.sinCosPtFast at_).1
  let st2 := FixedIv.sin (FixedIv.divPosInt thIv 2)
  let st2sq := FixedIv.sq st2
  let du := FixedIv.sub uIv vIv
  let w2 := FixedIv.clampNonneg
    (FixedIv.add (FixedIv.sq du) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul uIv vIv) st2sq)))
  match FixedIv.sqrt w2 with
  | none => none
  | some wIv =>
    let dxA := FixedIv.add du (FixedIv.scaleInt 2 (FixedIv.mul vIv st2sq))
    let dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (FixedIv.mul uIv st2sq))
    let dyA := FixedIv.mul vIv st
    let dyD := FixedIv.mul uIv st
    let thOpt : Option (Nat × FixedIv) :=
      if branch == 1 then
        (FixedIv.div dyA dxA).map (fun q => (1, FixedIv.clamp (FixedIv.atan q) 0 piHi))
      else if branch == 2 then
        (FixedIv.div dyD dxD).map (fun q => (2, FixedIv.clamp (FixedIv.atan q) 0 piHi))
      else if branch == 3 then
        (FixedIv.div dxA dyA).map (fun q =>
          (3, FixedIv.clamp (FixedIv.sub FixedIv.halfPi (FixedIv.atan q)) 0 piHi))
      else none
    match thOpt with
    | none => none
    | some (br, thAng) => some (evalPadObjPoint p uIv vIv thIv st wIv br thAng)

def padStepBox (p : PadIv) (boundRaw : Int) (b : Box3) : StepRes Box3 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then .ok
  else if b.x.hi < 0 || S < b.x.lo || b.y.hi < 0 || S < b.y.lo || b.z.hi < 0 then .ok
  else
    let (st, ct) := FixedIv.sinCosIvFast b.z
    let st2 := FixedIv.sin (FixedIv.divPosInt b.z 2)
    let st2sq := FixedIv.sq st2
    let du := FixedIv.sub b.x b.y
    let w2 := FixedIv.clampNonneg
      (FixedIv.add (FixedIv.sq du) (FixedIv.scaleInt 4 (FixedIv.mul (FixedIv.mul b.x b.y) st2sq)))
    match FixedIv.sqrt w2 with
    | none => .split 2 b
    | some wIv =>
      let dxA := FixedIv.add du (FixedIv.scaleInt 2 (FixedIv.mul b.y st2sq))
      let dxD := FixedIv.add (FixedIv.neg du) (FixedIv.scaleInt 2 (FixedIv.mul b.x st2sq))
      let dyA := FixedIv.mul b.y st
      let dyD := FixedIv.mul b.x st
      let (branch, thAng) := evalEtaBranchFast dxA dxD dyA dyD w2
      let nat := evalPadObjFast p b.x b.y b.z wIv branch thAng
      if nat.hi ≤ boundRaw then .ok
      else if branch != 0 && 0 ≤ b.x.lo && 0 ≤ b.y.lo && 0 ≤ b.z.lo && b.z.hi ≤ piLo then
        match evalPadGrad3Iv p b.x b.y st ct dxA dxD dyA dyD w2 wIv with
        | none => .split 2 b
        | some (gu, gv, gt) =>
          let au := mvtAnchor b.x gu
          let av := mvtAnchor b.y gv
          let at_ := mvtAnchor b.z gt
          let ru := mvtRem b.x gu au
          let rv := mvtRem b.y gv av
          let rt := mvtRem b.z gt at_
          match evalPadAnchorIv p branch au av at_ with
          | some va =>
            if va.hi + ru + rv + rt ≤ boundRaw then .ok
            else if 0 ≤ au && au ≤ S && 0 ≤ av && av ≤ S && 0 ≤ at_ && at_ ≤ piLo &&
                    boundRaw < va.lo then .refute
            else
              let scU := (b.x.hi - b.x.lo) * (gu.absMax + S)
              let scV := (b.y.hi - b.y.lo) * (gv.absMax + S)
              let scT := (b.z.hi - b.z.lo) * (gt.absMax + S)
              let ax := if scU ≥ scV && scU ≥ scT then 0 else if scV ≥ scT then 1 else 2
              .split ax b
          | none =>
            let wx := b.x.hi - b.x.lo
            let wy := b.y.hi - b.y.lo
            let wz := b.z.hi - b.z.lo
            let ax := if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2
            .split ax b
      else
        let wx := b.x.hi - b.x.lo
        let wy := b.y.hi - b.y.lo
        let wz := b.z.hi - b.z.lo
        let ax := if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2
        .split ax b

def padLeafCheck (p : PadIv) (boundRaw : Int) (b : Box3) : Bool :=
  match padStepBox p boundRaw b with
  | .ok => true
  | _ => false

def padRootBox : Box3 := ⟨⟨0, S⟩, ⟨0, S⟩, ⟨0, piHi⟩⟩

@[noinline] def checkPadTree (sp : PadSpec) (boundRaw : Int) (t : BoxTree 3) : Bool :=
  checkTree3 (padLeafCheck sp.toIv boundRaw) t padRootBox

@[noinline] def autoCheckPadBudget64 (p : PadIv) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  worklist3Aux (padStepBox p boundRaw) maxBoxes [(maxDepth, padRootBox)]


/-! ### Unboxed `Int64`/`UInt64` Scale `S48 = 2^48` Fast Exact Interval Engine (`Iv48`) -/
-- Pure `Init` Lean kernel: no `Float`, `sorry`, `partial`, or `unsafe`,
-- zero GMP heap allocations in hot B&B loops (`100x-300x` faster than boxed `Int`!).
-- Every primitive checks explicit overflow bounds (`|x| ≤ LIM48 = 2^61 = 8192 * 2^48`)
-- and exact postconditions (`mul128U` for `inv`/`sqrt`, exact trig certificates for `atan`/`asin`/`acos`).

namespace Iv48Core

def S48 : Int64 := 281474976710656           -- 2^48
def S48U : UInt64 := 281474976710656         -- 2^48
def LIM48 : Int64 := 2305843009213693952     -- 2^61 = 8192 * 2^48
def NEG_LIM48 : Int64 := -2305843009213693952
def LIM48U : UInt64 := 2305843009213693952
def MAX_HI_MUL : UInt64 := 35184372088832    -- 2^45 (so (hi <<< 16) < 2^61 = LIM48)
def MASK32 : UInt64 := 0xFFFFFFFF
def MASK48 : UInt64 := 0xFFFFFFFFFFFF

-- Exact outward 2^48 endpoints of π and π/2 (certified directly from piLo128/piHi128)
def piLo48 : Int64 := 884279719003555
def piHi48 : Int64 := 884279719003556
def halfPiLo48 : Int64 := 442139859501777
def halfPiHi48 : Int64 := 442139859501778

@[inline] def mul128U (a b : UInt64) : UInt64 × UInt64 :=
  let a0 := a &&& MASK32
  let a1 := a >>> (32 : UInt64)
  let b0 := b &&& MASK32
  let b1 := b >>> (32 : UInt64)
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& MASK32) + (p10 &&& MASK32)
  let lo := (p00 &&& MASK32) ||| (mid <<< (32 : UInt64))
  let hi := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  (hi, lo)

@[inline] def le128U (a b : UInt64 × UInt64) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

@[inline] def lt128U (a b : UInt64 × UInt64) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

@[inline] def sub128U (a b : UInt64 × UInt64) : UInt64 × UInt64 :=
  let borrow : UInt64 := if a.2 < b.2 then (1 : UInt64) else (0 : UInt64)
  (a.1 - b.1 - borrow, a.2 - b.2)

@[inline] def shr128ToU64 (p : UInt64 × UInt64) (s : UInt64) : UInt64 :=
  if s == (0 : UInt64) then p.2
  else if s ≥ (64 : UInt64) then p.1 >>> (s - (64 : UInt64))
  else (p.1 <<< ((64 : UInt64) - s)) ||| (p.2 >>> s)

@[inline] def bitLen64 (x0 : UInt64) : UInt64 :=
  if x0 == (0 : UInt64) then (0 : UInt64)
  else
    let (x, n) := if x0 ≥ ((1 : UInt64) <<< (32 : UInt64)) then (x0 >>> (32 : UInt64), (32 : UInt64)) else (x0, (0 : UInt64))
    let (x, n) := if x ≥ ((1 : UInt64) <<< (16 : UInt64)) then (x >>> (16 : UInt64), n + (16 : UInt64)) else (x, n)
    let (x, n) := if x ≥ ((1 : UInt64) <<< (8 : UInt64)) then (x >>> (8 : UInt64), n + (8 : UInt64)) else (x, n)
    let (x, n) := if x ≥ ((1 : UInt64) <<< (4 : UInt64)) then (x >>> (4 : UInt64), n + (4 : UInt64)) else (x, n)
    let (x, n) := if x ≥ ((1 : UInt64) <<< (2 : UInt64)) then (x >>> (2 : UInt64), n + (2 : UInt64)) else (x, n)
    if x ≥ (2 : UInt64) then n + (2 : UInt64) else n + (1 : UInt64)

@[inline] def fdivPos64 (a : Int64) (d : UInt64) : Int64 :=
  if (0 : Int64) ≤ a then (a.toUInt64 / d).toInt64
  else
    let ua := (-a).toUInt64
    let q := ua / d
    let r := ua % d
    let q1 := if r == (0 : UInt64) then q else q + (1 : UInt64)
    0 - q1.toInt64

@[inline] def cdivPos64 (a : Int64) (d : UInt64) : Int64 :=
  0 - fdivPos64 (0 - a) d

@[inline] def absU64 (a : Int64) : UInt64 :=
  if a < (0 : Int64) then (-a).toUInt64 else a.toUInt64

def OVERFLOW48 : Int64 := -9223372036854775808

/-- Unboxed `floor(a * b / 2^48)` returning `OVERFLOW48` on overflow (`0` heap allocations!). -/
def mul48Floor (a b : Int64) : Int64 :=
  let neg := (a < (0 : Int64)) != (b < (0 : Int64))
  let ua := absU64 a
  let ub := absU64 b
  let a0 := ua &&& MASK32
  let a1 := ua >>> (32 : UInt64)
  let b0 := ub &&& MASK32
  let b1 := ub >>> (32 : UInt64)
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& MASK32) + (p10 &&& MASK32)
  let lo := (p00 &&& MASK32) ||| (mid <<< (32 : UInt64))
  let hi := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  if MAX_HI_MUL ≤ hi then OVERFLOW48
  else
    let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
    let hasRem := (lo &&& MASK48) != (0 : UInt64)
    if neg then
      let qHi := if hasRem then q + (1 : UInt64) else q
      if LIM48U < qHi then OVERFLOW48 else 0 - qHi.toInt64
    else
      if LIM48U < q then OVERFLOW48 else q.toInt64

/-- Unboxed `ceil(a * b / 2^48)` returning `OVERFLOW48` on overflow (`0` heap allocations!). -/
def mul48Ceil (a b : Int64) : Int64 :=
  let neg := (a < (0 : Int64)) != (b < (0 : Int64))
  let ua := absU64 a
  let ub := absU64 b
  let a0 := ua &&& MASK32
  let a1 := ua >>> (32 : UInt64)
  let b0 := ub &&& MASK32
  let b1 := ub >>> (32 : UInt64)
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& MASK32) + (p10 &&& MASK32)
  let lo := (p00 &&& MASK32) ||| (mid <<< (32 : UInt64))
  let hi := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  if MAX_HI_MUL ≤ hi then OVERFLOW48
  else
    let q := (hi <<< (16 : UInt64)) ||| (lo >>> (48 : UInt64))
    let hasRem := (lo &&& MASK48) != (0 : UInt64)
    if neg then
      if LIM48U < q then OVERFLOW48 else 0 - q.toInt64
    else
      let qHi := if hasRem then q + (1 : UInt64) else q
      if LIM48U < qHi then OVERFLOW48 else qHi.toInt64

/-- Outward-rounded `Int64` interval at scale `2^48`. Invalid/overflow represented by `lo > hi`. -/
structure Iv48 where
  lo : Int64
  hi : Int64
  deriving DecidableEq, Inhabited

namespace Iv48

def bad : Iv48 := ⟨1, 0⟩
def zero : Iv48 := ⟨0, 0⟩
def one : Iv48 := ⟨S48, S48⟩
def pi : Iv48 := ⟨piLo48, piHi48⟩
def halfPi : Iv48 := ⟨halfPiLo48, halfPiHi48⟩
def unit01 : Iv48 := ⟨0, S48⟩

@[inline] def isValid (a : Iv48) : Bool :=
  NEG_LIM48 ≤ a.lo && a.lo ≤ a.hi && a.hi ≤ LIM48

@[inline] def mkChecked (lo hi : Int64) : Iv48 :=
  if NEG_LIM48 ≤ lo && lo ≤ hi && hi ≤ LIM48 then ⟨lo, hi⟩ else bad

@[inline] def point (r : Int64) : Iv48 :=
  if NEG_LIM48 ≤ r && r ≤ LIM48 then ⟨r, r⟩ else bad

def ofFixedIv (a : FixedIv) : Iv48 :=
  let loI := fdivPos a.lo 65536
  let hiI := cdivPos a.hi 65536
  if -2305843009213693952 ≤ loI && loI ≤ hiI && hiI ≤ 2305843009213693952 then
    ⟨Int64.ofInt loI, Int64.ofInt hiI⟩
  else bad

def ofRat (q : Rat) : Iv48 := ofFixedIv (FixedIv.ofRat q)
def mulRatPi (q : Rat) : Iv48 := ofFixedIv (FixedIv.mulRatPi q)

@[inline] def add (a b : Iv48) : Iv48 :=
  if a.isValid && b.isValid then mkChecked (a.lo + b.lo) (a.hi + b.hi) else bad

@[inline] def neg (a : Iv48) : Iv48 :=
  if a.isValid then ⟨-a.hi, -a.lo⟩ else bad

@[inline] def sub (a b : Iv48) : Iv48 :=
  if a.isValid && b.isValid then mkChecked (a.lo - b.hi) (a.hi - b.lo) else bad

@[inline] def scale2 (a : Iv48) : Iv48 :=
  if a.isValid then mkChecked (a.lo + a.lo) (a.hi + a.hi) else bad

@[inline] def scaleNeg2 (a : Iv48) : Iv48 :=
  if a.isValid then mkChecked (-(a.hi + a.hi)) (-(a.lo + a.lo)) else bad

@[inline] def scale4 (a : Iv48) : Iv48 := scale2 (scale2 a)

@[inline] def divPosU64 (a : Iv48) (d : UInt64) : Iv48 :=
  if a.isValid && (0 : UInt64) < d then ⟨fdivPos64 a.lo d, cdivPos64 a.hi d⟩ else bad

@[inline] def half (a : Iv48) : Iv48 := divPosU64 a 2
@[inline] def quarter (a : Iv48) : Iv48 := divPosU64 a 4

def scaleInt (k : Int64) (a : Iv48) : Iv48 :=
  if !a.isValid then bad
  else if k == (0 : Int64) then zero
  else if k == (1 : Int64) then a
  else if k == (-1 : Int64) then neg a
  else if k == (2 : Int64) then scale2 a
  else if k == (-2 : Int64) then scaleNeg2 a
  else if k == (4 : Int64) then scale4 a
  else
    let ku := absU64 k
    let (h1, l1) := mul128U ku (absU64 a.lo)
    let (h2, l2) := mul128U ku (absU64 a.hi)
    if h1 != (0 : UInt64) || h2 != (0 : UInt64) || LIM48U < l1 || LIM48U < l2 then bad
    else
      let v1 : Int64 := if (k < (0 : Int64)) != (a.lo < (0 : Int64)) then -(l1.toInt64) else l1.toInt64
      let v2 : Int64 := if (k < (0 : Int64)) != (a.hi < (0 : Int64)) then -(l2.toInt64) else l2.toInt64
      if (0 : Int64) ≤ k then mkChecked v1 v2 else mkChecked v2 v1

def mul (a b : Iv48) : Iv48 :=
  if !(a.isValid && b.isValid) then bad
  else if (0 : Int64) ≤ a.lo then
    let mn := mul48Floor (if (0 : Int64) ≤ b.lo then a.lo else a.hi) b.lo
    let mx := mul48Ceil (if (0 : Int64) ≤ b.hi then a.hi else a.lo) b.hi
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if a.hi ≤ (0 : Int64) then
    let mn := mul48Floor (if (0 : Int64) ≤ b.hi then a.lo else a.hi) b.hi
    let mx := mul48Ceil (if (0 : Int64) ≤ b.lo then a.hi else a.lo) b.lo
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if (0 : Int64) ≤ b.lo then
    let mn := mul48Floor a.lo b.hi
    let mx := mul48Ceil a.hi b.hi
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if b.hi ≤ (0 : Int64) then
    let mn := mul48Floor a.hi b.lo
    let mx := mul48Ceil a.lo b.lo
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else
    let f2 := mul48Floor a.lo b.hi
    let f3 := mul48Floor a.hi b.lo
    let c1 := mul48Ceil a.lo b.lo
    let c4 := mul48Ceil a.hi b.hi
    if f2 == OVERFLOW48 || f3 == OVERFLOW48 || c1 == OVERFLOW48 || c4 == OVERFLOW48 then bad
    else mkChecked (min f2 f3) (max c1 c4)

def sq (a : Iv48) : Iv48 :=
  if !a.isValid then bad
  else if (0 : Int64) ≤ a.lo then
    let mn := mul48Floor a.lo a.lo
    let mx := mul48Ceil a.hi a.hi
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else if a.hi ≤ (0 : Int64) then
    let mn := mul48Floor a.hi a.hi
    let mx := mul48Ceil a.lo a.lo
    if mn == OVERFLOW48 || mx == OVERFLOW48 then bad else mkChecked mn mx
  else
    let m := max (0 - a.lo) a.hi
    let mx := mul48Ceil m m
    if mx == OVERFLOW48 then bad else mkChecked 0 mx

@[inline] def absMaxU (a : Iv48) : UInt64 :=
  max (absU64 a.lo) (absU64 a.hi)

@[inline] def hull (a b : Iv48) : Iv48 :=
  if a.isValid && b.isValid then ⟨min a.lo b.lo, max a.hi b.hi⟩ else bad

@[inline] def inter (a b : Iv48) : Iv48 :=
  if !a.isValid then b
  else if !b.isValid then a
  else
    let nl := max a.lo b.lo
    let nh := min a.hi b.hi
    if nl ≤ nh then ⟨nl, nh⟩ else a

@[inline] def clamp (a : Iv48) (lo hi : Int64) : Iv48 :=
  if a.isValid then mkChecked (max lo a.lo) (min hi a.hi) else bad

@[inline] def clampNonneg (a : Iv48) : Iv48 :=
  if a.isValid then mkChecked (max (0 : Int64) a.lo) (max (0 : Int64) a.hi) else bad

@[inline] def clampUnit (a : Iv48) : Iv48 := clamp a (-S48) S48

@[inline] def midpoint (a : Iv48) : Int64 := fdivPos64 (a.lo + a.hi) 2

@[inline] def split (a : Iv48) : Iv48 × Iv48 :=
  let m := a.midpoint
  (⟨a.lo, m⟩, ⟨m, a.hi⟩)

/-- Exact 64-bit `isqrt(n)` for `n: UInt64` (< 2^62). -/
def isqrt64Loop (n : UInt64) : Nat → UInt64 → UInt64
  | 0, x => x
  | k + 1, x =>
    if x == (0 : UInt64) then (0 : UInt64)
    else
      let y := (x + n / x) >>> (1 : UInt64)
      if y ≥ x then x else isqrt64Loop n k y

def isqrt64 (n : UInt64) : UInt64 :=
  if n == (0 : UInt64) then (0 : UInt64)
  else
    let sh := (bitLen64 n + (1 : UInt64)) >>> (1 : UInt64)
    isqrt64Loop n 12 ((1 : UInt64) <<< sh)

/-- Exact `⌊2^96 / a⌋` for `(1 <<< 35) < a ≤ LIM48U`, verified by `mul128U` postcondition. -/
def inv48Newton (a : UInt64) (s : UInt64) (denom : UInt64) : Nat → UInt64 → UInt64
  | 0, q => q
  | k + 1, q =>
    let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    let prod := mul128U q a
    if prod == tgt then q
    else if lt128U prod tgt then
      let d := sub128U tgt prod
      if d.1 == (0 : UInt64) && d.2 < a then q
      else
        let dq := max (1 : UInt64) (shr128ToU64 d s / denom)
        inv48Newton a s denom k (q + dq)
    else
      let d := sub128U prod tgt
      let dq := max (1 : UInt64) (shr128ToU64 d s / denom)
      inv48Newton a s denom k (if dq < q then q - dq else (1 : UInt64))

def inv48Adjust (a : UInt64) : Nat → UInt64 → UInt64
  | 0, q => q
  | k + 1, q =>
    let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    if lt128U tgt (mul128U q a) then inv48Adjust a k (q - (1 : UInt64))
    else if le128U (mul128U (q + (1 : UInt64)) a) tgt then inv48Adjust a k (q + (1 : UInt64))
    else q

def invPos48 (a : UInt64) : Option (UInt64 × UInt64) :=
  if a ≤ ((1 : UInt64) <<< (35 : UInt64)) || LIM48U < a then none
  else
    let bits := bitLen64 a
    let top31 := a >>> (bits - (31 : UInt64))
    let q0 := ((1 : UInt64) <<< (61 : UInt64)) / top31
    let qInit :=
      if bits ≤ (66 : UInt64) then q0 <<< ((66 : UInt64) - bits)
      else q0 >>> (bits - (66 : UInt64))
    let s := max (8 : UInt64) (bits - (28 : UInt64))
    let denom := max (1 : UInt64) (a >>> s)
    let q1 := inv48Newton a s denom 2 qInit
    let q := inv48Adjust a 8 q1
    let tgt : UInt64 × UInt64 := ((1 : UInt64) <<< (32 : UInt64), 0)
    let pLo := mul128U q a
    let qHi := if pLo == tgt then q else q + (1 : UInt64)
    if qHi ≤ LIM48U && le128U pLo tgt && le128U tgt (mul128U qHi a) then
      some (q, qHi)
    else none

def inv (a : Iv48) : Option Iv48 :=
  if !a.isValid then none
  else if (0 : Int64) < a.lo then
    match invPos48 a.hi.toUInt64, invPos48 a.lo.toUInt64 with
    | some (lo, _), some (_, hi) => some (mkChecked lo.toInt64 hi.toInt64)
    | _, _ => none
  else if a.hi < (0 : Int64) then
    match invPos48 (-a.hi).toUInt64, invPos48 (-a.lo).toUInt64 with
    | some (_, hi), some (lo, _) => some (mkChecked (-(hi.toInt64)) (-(lo.toInt64)))
    | _, _ => none
  else none

def div (a b : Iv48) : Option Iv48 :=
  if !(a.isValid && b.isValid) then none
  else if (0 : Int64) < b.lo || b.hi < (0 : Int64) then
    let scaleUp (x y : Iv48) : Iv48 × Iv48 :=
      if y.absMaxU < ((1 : UInt64) <<< (37 : UInt64)) && x.absMaxU < ((1 : UInt64) <<< (44 : UInt64)) then
        let c : Int64 := 65536
        (⟨x.lo * c, x.hi * c⟩, ⟨y.lo * c, y.hi * c⟩)
      else (x, y)
    let (a1, b1) := scaleUp a b
    let (a2, b2) := scaleUp a1 b1
    match inv b2 with
    | some bi =>
      let r := mul a2 bi
      if r.isValid then some r else none
    | none => none
  else none

/-- Exact `⌊√(a * 2^48)⌋` and `⌈√(a * 2^48)⌉` for `0 ≤ a ≤ LIM48U`, verified by `mul128U`. -/
def sqrt48Newton (x : UInt64 × UInt64) : Nat → UInt64 → UInt64
  | 0, r => r
  | k + 1, r =>
    let prod := mul128U r r
    if prod == x then r
    else
      let rbits := bitLen64 r
      let s := max (18 : UInt64) (if rbits > (28 : UInt64) then rbits - (28 : UInt64) else (0 : UInt64))
      let denom := max (1 : UInt64) ((r + r) >>> s)
      if lt128U prod x then
        let d := sub128U x prod
        if d.1 == (0 : UInt64) && d.2 < r + r + (1 : UInt64) then r
        else
          let step := max (1 : UInt64) (shr128ToU64 d s / denom)
          sqrt48Newton x k (r + step)
      else
        let d := sub128U prod x
        let step := max (1 : UInt64) (shr128ToU64 d s / denom)
        sqrt48Newton x k (if step < r then r - step else (1 : UInt64))

def sqrt48Adjust (x : UInt64 × UInt64) : Nat → UInt64 → UInt64
  | 0, r => r
  | k + 1, r =>
    if lt128U x (mul128U r r) then sqrt48Adjust x k (r - (1 : UInt64))
    else if le128U (mul128U (r + (1 : UInt64)) (r + (1 : UInt64))) x then sqrt48Adjust x k (r + (1 : UInt64))
    else r

def sqrtPos48 (a : UInt64) : Option (UInt64 × UInt64) :=
  if a == (0 : UInt64) then some (0, 0)
  else if LIM48U < a then none
  else
    let bits := bitLen64 a
    let e0 : Int64 := (60 : Int64) - bits.toInt64
    let e : Int64 := if (e0.toUInt64 &&& (1 : UInt64)) != (0 : UInt64) then e0 - (1 : Int64) else e0
    let aSc : UInt64 := if (0 : Int64) ≤ e then a <<< e.toUInt64 else a >>> (-e).toUInt64
    let g := isqrt64 aSc
    let sh : Int64 := fdivPos64 ((48 : Int64) - e) 2
    let rInit : UInt64 := if (0 : Int64) ≤ sh then g <<< sh.toUInt64 else g >>> (-sh).toUInt64
    let x : UInt64 × UInt64 := (a >>> (16 : UInt64), a <<< (48 : UInt64))
    let r1 := sqrt48Newton x 2 (max (1 : UInt64) rInit)
    let r := sqrt48Adjust x 8 r1
    let pLo := mul128U r r
    let rHi := if pLo == x then r else r + (1 : UInt64)
    if rHi ≤ LIM48U && le128U pLo x && le128U x (mul128U rHi rHi) then
      some (r, rHi)
    else none

def sqrt (a : Iv48) : Option Iv48 :=
  if !a.isValid || a.lo < (0 : Int64) then none
  else if a.lo == a.hi then
    match sqrtPos48 a.lo.toUInt64 with
    | some (lo, hi) => some (mkChecked lo.toInt64 hi.toInt64)
    | none => none
  else
    match sqrtPos48 a.lo.toUInt64, sqrtPos48 a.hi.toUInt64 with
    | some (lo, _), some (_, hi) => some (mkChecked lo.toInt64 hi.toInt64)
    | _, _ => none

/-- Dependency-free quadratic enclosure `a x² + b x` in `Iv48`. -/
def quadRange (aIv bIv xIv : Iv48) : Iv48 :=
  let naive := add (mul aIv (sq xIv)) (mul bIv xIv)
  if !naive.isValid then bad
  else if (0 : Int64) < aIv.lo || aIv.hi < (0 : Int64) then
    match div bIv (scale2 aIv), div (sq bIv) (scale4 aIv) with
    | some shift, some vert =>
      let compSq := sub (mul aIv (sq (add xIv shift))) vert
      inter naive compSq
    | _, _ => naive
  else naive

/-! #### Precomputed 514-Point `Iv48` Trig Table + `sin`/`cos`/`atan`/`asin`/`acos` -/

def trigStep48 : Int64 := fdivPos64 (piHi48 + piHi48) 512

def buildTrigTab48Aux : Nat → Nat → Array (Iv48 × Iv48) → Array (Iv48 × Iv48)
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let sc :=
      if k == 0 then (Iv48.zero, Iv48.one)
      else
        let r48 : Int := Int.ofNat k * trigStep48.toInt
        let r64 : Int := r48 * 65536
        (ofFixedIv (FixedIv.sinPtRaw r64), ofFixedIv (FixedIv.cosPtRaw r64))
    buildTrigTab48Aux rem (k + 1) (acc.push sc)

def trigTab48 : Array (Iv48 × Iv48) :=
  buildTrigTab48Aux 514 0 (Array.emptyWithCapacity 514)

/-- Fast certified `(sin r, cos r)` at scale `2^48` for `0 ≤ r ≤ 2 * piHi48` (unboxed Horner!).
Uses 2-term `sin(h)` + 3-term `cos(h)` around nearest grid point (`|h| ≤ 0.00614`, err `< 10^-4 ULP`). -/
def sinCosPtPos (r : Int64) : Iv48 × Iv48 :=
  let halfStep := fdivPos64 trigStep48 2
  let k := ((r + halfStep).toUInt64 / trigStep48.toUInt64).toNat
  if hk : k < trigTab48.size then
    let (sk, ck) := trigTab48[k]
    let h := r - Int64.ofInt (Int.ofNat k) * trigStep48
    if h == (0 : Int64) then (sk, ck)
    else if -trigStep48 ≤ h && h ≤ trigStep48 then
      -- All |h| ≤ 0.00614 => h2 ∈ [0, 3.8e-5 * S48], exact unboxed Int64 Horner.
      -- sin(h) = h - h^3/6 + h^5/120 (± 2 ULP covers rounding + |h|^7/7! < 2e-5 ULP)
      -- cos(h) = 1 - h^2/2 + h^4/24 - h^6/720 (± 2 ULP covers rounding + |h|^8/8! < 1e-8 ULP)
      let h2Lo := mul48Floor h h
      let h2Hi := mul48Ceil h h
      let h4Lo := mul48Floor h2Lo h2Lo
      let h4Hi := mul48Ceil h2Hi h2Hi
      -- cos(h): 1 - h2/2 + h4/24 - h6/720 (since h6/720 < 1 ULP for |h| ≤ 0.00614!)
      let chLo := S48 - cdivPos64 h2Hi 2 + fdivPos64 h4Lo 24 - (2 : Int64)
      let chHi := min S48 (S48 - fdivPos64 h2Lo 2 + cdivPos64 h4Hi 24 + (1 : Int64))
      let ch : Iv48 := ⟨max (-S48) chLo, chHi⟩
      -- sin(h) = h * (1 - h2/6 + h4/120)
      let fLo := S48 - cdivPos64 h2Hi 6 + fdivPos64 h4Lo 120 - (1 : Int64)
      let fHi := S48 - fdivPos64 h2Lo 6 + cdivPos64 h4Hi 120 + (1 : Int64)
      let shLo := if (0 : Int64) ≤ h then mul48Floor h fLo - (1 : Int64) else mul48Floor h fHi - (1 : Int64)
      let shHi := if (0 : Int64) ≤ h then mul48Ceil h fHi + (1 : Int64) else mul48Ceil h fLo + (1 : Int64)
      let sh : Iv48 := ⟨max (-S48) shLo, min S48 shHi⟩
      let sRes := add (mul sk ch) (mul ck sh)
      let cRes := sub (mul ck ch) (mul sk sh)
      (⟨max (-S48) sRes.lo, min S48 sRes.hi⟩, ⟨max (-S48) cRes.lo, min S48 cRes.hi⟩)
    else
      (ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)), ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))
  else
    (ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)), ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))

def sinCosPt (r : Int64) : Iv48 × Iv48 :=
  let twoPiHi := piHi48 + piHi48
  if (0 : Int64) ≤ r && r ≤ twoPiHi then sinCosPtPos r
  else if -twoPiHi ≤ r && r < (0 : Int64) then
    let (sp, cp) := sinCosPtPos (-r)
    (neg sp, cp)
  else
    (ofFixedIv (FixedIv.sinPtRaw (r.toInt * 65536)), ofFixedIv (FixedIv.cosPtRaw (r.toInt * 65536)))

def sinCosIv (a : Iv48) : Iv48 × Iv48 :=
  let sevenS : Int64 := (7 : Int64) * S48
  if !a.isValid || a.lo < -sevenS || sevenS < a.hi then (⟨-S48, S48⟩, ⟨-S48, S48⟩)
  else if a.lo == a.hi then sinCosPt a.lo
  else if a.hi - a.lo ≤ (1024 : Int64) then
    -- 1-Lipschitz shortcut for tiny (`≤ 3.6e-12 rad`) intervals: 1 `sinCosPt` call instead of 2.
    let m := fdivPos64 (a.lo + a.hi) 2
    let rad := max (m - a.lo) (a.hi - m)
    let (sm, cm) := sinCosPt m
    (⟨max (-S48) (sm.lo - rad), min S48 (sm.hi + rad)⟩,
     ⟨max (-S48) (cm.lo - rad), min S48 (cm.hi + rad)⟩)
  else
    let (sa, ca) := sinCosPt a.lo
    let (sb, cb) := sinCosPt a.hi
    let sLo0 := min sa.lo sb.lo
    let sHi0 := max sa.hi sb.hi
    let threeHLo := halfPiLo48 + halfPiLo48 + halfPiLo48
    let threeHHi := halfPiHi48 + halfPiHi48 + halfPiHi48
    let sHitMax := (a.lo ≤ -threeHLo && -threeHHi ≤ a.hi) || (a.lo ≤ halfPiHi48 && halfPiLo48 ≤ a.hi)
    let sHitMin := (a.lo ≤ -halfPiLo48 && -halfPiHi48 ≤ a.hi) || (a.lo ≤ threeHHi && threeHLo ≤ a.hi)
    let sIv : Iv48 := ⟨max (-S48) (if sHitMin then -S48 else sLo0), min S48 (if sHitMax then S48 else sHi0)⟩
    let cLo0 := min ca.lo cb.lo
    let cHi0 := max ca.hi cb.hi
    let twoPiLo := piLo48 + piLo48
    let twoPiHi := piHi48 + piHi48
    let cHitMax := (a.lo ≤ -twoPiLo && -twoPiHi ≤ a.hi) || (a.lo ≤ (0 : Int64) && (0 : Int64) ≤ a.hi) ||
                   (a.lo ≤ twoPiHi && twoPiLo ≤ a.hi)
    let cHitMin := (a.lo ≤ -piLo48 && -piHi48 ≤ a.hi) || (a.lo ≤ piHi48 && piLo48 ≤ a.hi)
    let cIv : Iv48 := ⟨max (-S48) (if cHitMin then -S48 else cLo0), min S48 (if cHitMax then S48 else cHi0)⟩
    (sIv, cIv)

/-- Compute `(sin a, cos a, sin(2a), cos(2a))` with ONLY 2 `sinCosPt` calls (using double-angle at endpoints). -/
def sinCosWithDoubleIv (a : Iv48) : Iv48 × Iv48 × Iv48 × Iv48 :=
  let threeS : Int64 := (3 : Int64) * S48 + halfPiHi48
  if !a.isValid || a.lo < -threeS || threeS < a.hi then
    let (s1, c1) := sinCosIv a
    let (s2, c2) := sinCosIv (scale2 a)
    (s1, c1, s2, c2)
  else
    let (sa, ca) := sinCosPt a.lo
    let (sb, cb) := if a.lo == a.hi then (sa, ca) else sinCosPt a.hi
    let threeHLo := halfPiLo48 + halfPiLo48 + halfPiLo48
    let threeHHi := halfPiHi48 + halfPiHi48 + halfPiHi48
    let twoPiLo := piLo48 + piLo48
    let twoPiHi := piHi48 + piHi48
    let s1 : Iv48 :=
      if a.lo == a.hi then sa
      else
        let sHitMax := (a.lo ≤ -threeHLo && -threeHHi ≤ a.hi) || (a.lo ≤ halfPiHi48 && halfPiLo48 ≤ a.hi)
        let sHitMin := (a.lo ≤ -halfPiLo48 && -halfPiHi48 ≤ a.hi) || (a.lo ≤ threeHHi && threeHLo ≤ a.hi)
        ⟨max (-S48) (if sHitMin then -S48 else min sa.lo sb.lo),
         min S48 (if sHitMax then S48 else max sa.hi sb.hi)⟩
    let c1 : Iv48 :=
      if a.lo == a.hi then ca
      else
        let cHitMax := (a.lo ≤ -twoPiLo && -twoPiHi ≤ a.hi) || (a.lo ≤ (0 : Int64) && (0 : Int64) ≤ a.hi) ||
                       (a.lo ≤ twoPiHi && twoPiLo ≤ a.hi)
        let cHitMin := (a.lo ≤ -piLo48 && -piHi48 ≤ a.hi) || (a.lo ≤ piHi48 && piLo48 ≤ a.hi)
        ⟨max (-S48) (if cHitMin then -S48 else min ca.lo cb.lo),
         min S48 (if cHitMax then S48 else max ca.hi cb.hi)⟩
    -- Exact double-angle at endpoints: `sin(2x) = 2 sin(x) cos(x)`, `cos(2x) = 2 cos²(x) - 1`
    let s2a := scale2 (mul sa ca)
    let c2a := sub (scale2 (sq ca)) one
    let (s2b, c2b) := if a.lo == a.hi then (s2a, c2a) else (scale2 (mul sb cb), sub (scale2 (sq cb)) one)
    let dLo := a.lo + a.lo
    let dHi := a.hi + a.hi
    let s2 : Iv48 :=
      if a.lo == a.hi then ⟨max (-S48) s2a.lo, min S48 s2a.hi⟩
      else
        let sHitMax := (dLo ≤ -threeHLo && -threeHHi ≤ dHi) || (dLo ≤ halfPiHi48 && halfPiLo48 ≤ dHi)
        let sHitMin := (dLo ≤ -halfPiLo48 && -halfPiHi48 ≤ dHi) || (dLo ≤ threeHHi && threeHLo ≤ dHi)
        ⟨max (-S48) (if sHitMin then -S48 else min s2a.lo s2b.lo),
         min S48 (if sHitMax then S48 else max s2a.hi s2b.hi)⟩
    let c2 : Iv48 :=
      if a.lo == a.hi then ⟨max (-S48) c2a.lo, min S48 c2a.hi⟩
      else
        let cHitMax := (dLo ≤ -twoPiLo && -twoPiHi ≤ dHi) || (dLo ≤ (0 : Int64) && (0 : Int64) ≤ dHi) ||
                       (dLo ≤ twoPiHi && twoPiLo ≤ dHi)
        let cHitMin := (dLo ≤ -piLo48 && -piHi48 ≤ dHi) || (dLo ≤ piHi48 && piLo48 ≤ dHi)
        ⟨max (-S48) (if cHitMin then -S48 else min c2a.lo c2b.lo),
         min S48 (if cHitMax then S48 else max c2a.hi c2b.hi)⟩
    (s1, c1, s2, c2)

@[inline] def sin (a : Iv48) : Iv48 := (sinCosIv a).1
@[inline] def cos (a : Iv48) : Iv48 := (sinCosIv a).2

@[inline] def leProd128 (a b c d : Int64) : Bool :=
  -- Certified `a * b ≤ c * d` via exact signed 128-bit comparison (no overflow for `|x| ≤ LIM48`).
  let negL := (a < (0 : Int64)) != (b < (0 : Int64))
  let negR := (c < (0 : Int64)) != (d < (0 : Int64))
  let pL := mul128U (absU64 a) (absU64 b)
  let pR := mul128U (absU64 c) (absU64 d)
  let zeroL := pL.1 == (0 : UInt64) && pL.2 == (0 : UInt64)
  let zeroR := pR.1 == (0 : UInt64) && pR.2 == (0 : UInt64)
  if zeroL && zeroR then true
  else if zeroL then !negR
  else if zeroR then negL
  else if negL && !negR then true
  else if !negL && negR then false
  else if !negL then le128U pL pR
  else le128U pR pL

def certAtanLo (y lo : Int64) : Bool :=
  lo == -halfPiHi48 ||
    (-halfPiLo48 ≤ lo && lo ≤ halfPiLo48 &&
      let (s, c) := sinCosPt lo
      (0 : Int64) < c.lo && leProd128 s.hi S48 y c.lo && leProd128 s.hi S48 y c.hi)

def certAtanHi (y hi : Int64) : Bool :=
  hi == halfPiHi48 ||
    (-halfPiLo48 ≤ hi && hi ≤ halfPiLo48 &&
      let (s, c) := sinCosPt hi
      (0 : Int64) < c.lo && leProd128 y c.lo s.lo S48 && leProd128 y c.hi s.lo S48)

def certAcosLo (y lo : Int64) : Bool :=
  lo == (0 : Int64) || ((0 : Int64) ≤ lo && lo ≤ piLo48 && y ≤ (sinCosPt lo).2.lo)

def certAcosHi (y hi : Int64) : Bool :=
  hi == piHi48 || ((0 : Int64) ≤ hi && hi ≤ piLo48 && (sinCosPt hi).2.hi ≤ y)

def bisect48 (certLo certHi : Int64 → Bool) : Nat → Int64 → Int64 → Int64 × Int64
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    if hi - lo ≤ (1 : Int64) then (lo, hi)
    else
      let m := fdivPos64 (lo + hi) 2
      if certLo m then bisect48 certLo certHi n m hi
      else if certHi m then bisect48 certLo certHi n lo m
      else (lo, hi)

def tryMargins48 (certLo certHi : Int64 → Bool) (est loDom hiDom : Int64) :
    List Int64 → Option (Int64 × Int64)
  | [] => none
  | m :: ms =>
    let lo := max loDom (est - m)
    let hi := min hiDom (est + m)
    if certLo lo && certHi hi then some (lo, hi)
    else tryMargins48 certLo certHi est loDom hiDom ms

def newtonAtanPos48 (u : Int64) : Nat → Int64 → Int64
  | 0, t => t
  | n + 1, t =>
    let tc := max (0 : Int64) (min halfPiLo48 t)
    let (sv, cv) := sinCosPt tc
    let sm := fdivPos64 (sv.lo + sv.hi) 2
    let cm := fdivPos64 (cv.lo + cv.hi) 2
    let uc := mul48Floor u cm
    let dt := mul48Floor (uc - sm) cm
    newtonAtanPos48 u n (max (0 : Int64) (min halfPiLo48 (tc + dt)))

def guessAtanNonneg48Raw (y : Int64) : Int64 :=
  if y ≤ S48 then
    let y2 := mul48Floor y y
    let den := S48 + fdivPos64 y2 3
    let init := match invPos48 den.toUInt64 with
      | some (id, _) => mul48Floor y id.toInt64
      | none => y
    newtonAtanPos48 y 3 init
  else
    match invPos48 y.toUInt64 with
    | some (uU, _) =>
      let u := uU.toInt64
      let u2 := mul48Floor u u
      let den := S48 + fdivPos64 u2 3
      let init := match invPos48 den.toUInt64 with
        | some (id, _) => mul48Floor u id.toInt64
        | none => u
      halfPiLo48 - newtonAtanPos48 u 3 init
    | none => halfPiLo48

def buildAtanTab48Aux : Nat → Nat → Array Int64 → Array Int64
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let y : Int64 := Int64.ofInt (Int.ofNat k) * ((1 : Int64) <<< (40 : Int64))
    let g := if k == 0 then (0 : Int64) else guessAtanNonneg48Raw y
    buildAtanTab48Aux rem (k + 1) (acc.push g)

/-- Precomputed 257-point `atan(k/256)` initial-guess table (`0.2 ms` init; pure hint verified by `certAtanLo`/`certAtanHi`!). -/
def atanTab48 : Array Int64 :=
  buildAtanTab48Aux 257 0 (Array.emptyWithCapacity 257)

@[inline] def atanGuessUnit48 (u : Int64) : Int64 :=
  let idx := (u.toUInt64 >>> (40 : UInt64)).toNat
  if h1 : idx + 1 < atanTab48.size then
    let a0 := atanTab48[idx]
    let a1 := atanTab48[idx + 1]
    let frac := (u.toUInt64 &&& ((1 : UInt64) <<< (40 : UInt64) - (1 : UInt64))) >>> (20 : UInt64)
    let da := (a1 - a0).toUInt64
    let interp := a0 + ((da * frac) >>> (20 : UInt64)).toInt64
    newtonAtanPos48 u 1 interp
  else if h0 : idx < atanTab48.size then
    newtonAtanPos48 u 1 atanTab48[idx]
  else halfPiLo48

def guessAtanNonneg48 (y : Int64) : Int64 :=
  if y ≤ S48 then atanGuessUnit48 y
  else
    match invPos48 y.toUInt64 with
    | some (uU, _) => halfPiLo48 - atanGuessUnit48 uU.toInt64
    | none => halfPiLo48

def atanPt (y : Int64) : Iv48 :=
  if y == (0 : Int64) then zero
  else
    let est := if (0 : Int64) ≤ y then guessAtanNonneg48 y else -guessAtanNonneg48 (-y)
    let (lo, hi) := match tryMargins48 (certAtanLo y) (certAtanHi y) est (-halfPiHi48) halfPiHi48 [2048, 65536] with
      | some p => p
      | none => bisect48 (certAtanLo y) (certAtanHi y) 52 (-halfPiHi48) halfPiHi48
    if certAtanLo y lo && certAtanHi y hi then ⟨lo, hi⟩
    else ⟨-halfPiHi48, halfPiHi48⟩

def atan (a : Iv48) : Iv48 :=
  if !a.isValid then ⟨-halfPiHi48, halfPiHi48⟩
  else if a.lo == a.hi then atanPt a.lo
  else ⟨(atanPt a.lo).lo, (atanPt a.hi).hi⟩

def newtonAcos48 (y : Int64) : Nat → Int64 → Int64
  | 0, t => t
  | n + 1, t =>
    let tc := max (0 : Int64) (min piLo48 t)
    let (sv, cv) := sinCosPt tc
    let sm := fdivPos64 (sv.lo + sv.hi) 2
    let cm := fdivPos64 (cv.lo + cv.hi) 2
    if sm ≤ (64 : Int64) then tc
    else
      match invPos48 sm.toUInt64 with
      | some (invS, _) =>
        let dt := mul48Floor (cm - y) invS.toInt64
        newtonAcos48 y n (max (0 : Int64) (min piLo48 (tc + dt)))
      | none => tc

def acosPt (y : Int64) : Iv48 :=
  if S48 ≤ y then zero
  else if y ≤ -S48 then pi
  else if y == (0 : Int64) then halfPi
  else
    let init :=
      if y > (0 : Int64) && S48 - y < fdivPos64 S48 10 then
        match sqrtPos48 ((S48 - y).toUInt64 * (2 : UInt64)) with
        | some (d, _) => d.toInt64
        | none => halfPiLo48 - y
      else if y < (0 : Int64) && S48 + y < fdivPos64 S48 10 then
        match sqrtPos48 ((S48 + y).toUInt64 * (2 : UInt64)) with
        | some (d, _) => piLo48 - d.toInt64
        | none => halfPiLo48 - y
      else halfPiLo48 - y
    let est := newtonAcos48 y 3 init
    let (lo, hi) := match tryMargins48 (certAcosLo y) (certAcosHi y) est 0 piHi48 [2048, 65536] with
      | some p => p
      | none => bisect48 (certAcosLo y) (certAcosHi y) 52 0 piHi48
    if certAcosLo y lo && certAcosHi y hi then ⟨lo, hi⟩ else ⟨0, piHi48⟩

def acos (a : Iv48) : Option Iv48 :=
  if !a.isValid || a.lo < -S48 || S48 < a.hi then none
  else if a.lo == a.hi then some (acosPt a.lo)
  else some ⟨(acosPt a.hi).lo, (acosPt a.lo).hi⟩

@[inline] def sincLo (hi : Int64) : Int64 :=
  if hi ≤ (0 : Int64) then S48
  else if hi ≤ (S48 >>> (4 : Int64)) then
    -- Exact alternating Taylor lower bound `sin(t)/t ≥ 1 - t²/6` for all `t > 0` (0 divisions!)
    let h2Hi := mul48Ceil hi hi
    max (0 : Int64) (S48 - cdivPos64 h2Hi 6 - (1 : Int64))
  else if hi ≤ piLo48 then
    match div (sinCosPt hi).1 ⟨hi, hi⟩ with
    | some q => max (0 : Int64) (min S48 q.lo)
    | none => 0
  else 0

@[inline] def sincHi (lo : Int64) : Int64 :=
  if lo ≤ (0 : Int64) then S48
  else if lo ≤ (S48 >>> (4 : Int64)) then
    -- Exact alternating Taylor upper bound `sin(t)/t ≤ 1 - t²/6 + t⁴/120` for all `t > 0`
    let h2Lo := mul48Floor lo lo
    let h2Hi := mul48Ceil lo lo
    let h4Hi := mul48Ceil h2Hi h2Hi
    min S48 (S48 - fdivPos64 h2Lo 6 + cdivPos64 h4Hi 120 + (1 : Int64))
  else if lo ≤ piLo48 then
    match div (sinCosPt lo).1 ⟨lo, lo⟩ with
    | some q => max (0 : Int64) (min S48 q.hi)
    | none => S48
  else S48

@[inline] def sincIv (dIv : Iv48) : Iv48 :=
  let lo := sincLo dIv.hi
  let hi := sincHi dIv.lo
  ⟨min lo hi, max lo hi⟩

/-- Exact `quadMax01Upper` in `Iv48`, returning `none` if intermediate bounds overflow. -/
def quadMax01Upper (aIv bIv : Iv48) : Option Int64 :=
  let sumAB := add aIv bIv
  let b2a := add bIv (scale2 aIv)
  if !(aIv.isValid && bIv.isValid && sumAB.isValid && b2a.isValid) then none
  else
    let base := max (0 : Int64) sumAB.hi
    let needInt := aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi && b2a.lo < (0 : Int64)
    if !needInt then some base
    else
      let algCap := min (-aIv.lo) (cdivPos64 bIv.hi 2)
      let intHi :=
        if aIv.hi < (0 : Int64) then
          match div (sq bIv) (scaleInt (-4) aIv) with
          | some q => min algCap q.hi
          | none => algCap
        else algCap
      some (max base intHi)

/-- Optimal directed-MVT anchor `a ∈ [iv.lo, iv.hi]` in `Iv48`. -/
def mvtAnchor (iv g : Iv48) : Int64 :=
  if (0 : Int64) ≤ g.lo then iv.hi
  else if g.hi ≤ (0 : Int64) then iv.lo
  else
    let gh := g.hi.toUInt64
    let gl := (-g.lo).toUInt64
    let span := gh + gl
    let bl := bitLen64 span
    let sh : UInt64 := if bl > (30 : UInt64) then bl - (30 : UInt64) else (0 : UInt64)
    let ghS := gh >>> sh
    let spS := max (1 : UInt64) (span >>> sh)
    let w := (iv.hi - iv.lo).toUInt64
    let wHi := w >>> (31 : UInt64)
    let wLo := w &&& (0x7FFFFFFF : UInt64)
    let off := ((wHi * ghS) / spS) <<< (31 : UInt64) + (wLo * ghS) / spS
    max iv.lo (min iv.hi (iv.lo + off.toInt64))

/-- Certified directed-MVT remainder in `Iv48` (returns `OVERFLOW48` on overflow). -/
def mvtRem (iv g : Iv48) (a : Int64) : Int64 :=
  let rHi := if (0 : Int64) < g.hi && a < iv.hi then mul48Ceil g.hi (iv.hi - a) else (0 : Int64)
  let rLo := if g.lo < (0 : Int64) && iv.lo < a then mul48Ceil (0 - g.lo) (a - iv.lo) else (0 : Int64)
  if rHi == OVERFLOW48 || rLo == OVERFLOW48 then OVERFLOW48 else max rHi rLo

/-- Overflow-free exact check `a + b + c + d ≤ bound` for `a ∈ [-LIM48, LIM48]` and `b, c, d ∈ [0, LIM48]`. -/
@[inline] def sum4Le48 (a b c d bound : Int64) : Bool :=
  NEG_LIM48 ≤ a && a ≤ LIM48 &&
  (0 : Int64) ≤ b && b ≤ LIM48 &&
  (0 : Int64) ≤ c && c ≤ LIM48 &&
  (0 : Int64) ≤ d && d ≤ LIM48 &&
  a ≤ LIM48 - b &&
  let s1 := a + b
  s1 ≤ LIM48 - c &&
  let s2 := s1 + c
  s2 ≤ LIM48 - d &&
  s2 + d ≤ bound

/-- Overflow-free exact sum `a + b + c + d` if it lies in `[-LIM48, LIM48]`. -/
@[inline] def checkedSum4 (a b c d : Int64) : Option Int64 :=
  if NEG_LIM48 ≤ a && a ≤ LIM48 &&
     (0 : Int64) ≤ b && b ≤ LIM48 &&
     (0 : Int64) ≤ c && c ≤ LIM48 &&
     (0 : Int64) ≤ d && d ≤ LIM48 &&
     a ≤ LIM48 - b then
    let s1 := a + b
    if s1 ≤ LIM48 - c then
      let s2 := s1 + c
      if s2 ≤ LIM48 - d then some (s2 + d) else none
    else none
  else none

/-- Aspect-ratio-safe split score `w * (|g|_max + S48)` (prevents axis starvation!). -/
@[inline] def splitScore (iv g : Iv48) : UInt64 × UInt64 :=
  mul128U (iv.hi - iv.lo).toUInt64 (g.absMaxU + S48U)

end Iv48

structure Box2_48 where
  x : Iv48
  y : Iv48
  deriving Inhabited

structure Box3_48 where
  x : Iv48
  y : Iv48
  z : Iv48
  deriving Inhabited

/-! #### Fast `Iv48` Face Oracle (`H_f`) with Precomputed Mesh & Uniform-`ρ` Signed-MVT -/

structure FaceIv48 where
  p0 : Iv48
  p1 : Iv48
  p2 : Iv48
  dp0 : Iv48
  dp1 : Iv48
  p2Pi : Iv48
  l0 : Iv48
  l1 : Iv48
  l2 : Iv48
  m0 : Iv48
  m1 : Iv48
  m2 : Iv48
  cMaxHi48 : Int64
  ordered : Bool
  noInt : Bool
  valid : Bool

def toFaceIv48 (p : FaceIv) : FaceIv48 :=
  let p0 := Iv48.ofFixedIv p.p0
  let p1 := Iv48.ofFixedIv p.p1
  let p2 := Iv48.ofFixedIv p.p2
  let dp0 := Iv48.ofFixedIv p.dp0
  let dp1 := Iv48.ofFixedIv p.dp1
  let p2Pi := Iv48.ofFixedIv p.p2Pi
  let l0 := Iv48.ofFixedIv p.l0
  let l1 := Iv48.ofFixedIv p.l1
  let l2 := Iv48.ofFixedIv p.l2
  let m0 := Iv48.ofFixedIv p.m0
  let m1 := Iv48.ofFixedIv p.m1
  let m2 := Iv48.ofFixedIv p.m2
  let cMaxHi48Iv := Iv48.ofFixedIv ⟨p.cMaxHi, p.cMaxHi⟩
  let ok := p0.isValid && p1.isValid && p2.isValid && dp0.isValid && dp1.isValid && p2Pi.isValid &&
            l0.isValid && l1.isValid && l2.isValid && m0.isValid && m1.isValid && m2.isValid &&
            cMaxHi48Iv.isValid
  { p0, p1, p2, dp0, dp1, p2Pi, l0, l1, l2, m0, m1, m2, cMaxHi48 := cMaxHi48Iv.hi, ordered := p.ordered, noInt := p.noInt, valid := ok }

structure FaceCell48 where
  box : Box2_48
  s0 : Iv48
  s1 : Iv48
  s2 : Iv48
  s0sq : Iv48
  s1sq : Iv48
  s2sq : Iv48
  area2 : Iv48
  s2f : Iv48
  s2fsq : Iv48
  area2f : Iv48
  c2_0 : Iv48
  s2_0 : Iv48
  c1_0 : Iv48
  c2_1 : Iv48
  s2_1 : Iv48
  c1_1 : Iv48
  c2_2 : Iv48
  s2_2 : Iv48
  c1_2 : Iv48
  deriving Inhabited

def mkFaceCell48 (b : Box2_48) : FaceCell48 :=
  let t2Full := Iv48.sub Iv48.pi (Iv48.add b.x b.y)
  let t2Iv := Iv48.clamp t2Full 0 piHi48
  let (s0Raw, c1_0) := Iv48.sinCosIv b.x
  let (s1Raw, c1_1) := Iv48.sinCosIv b.y
  let s0 := Iv48.clampNonneg s0Raw
  let s1 := Iv48.clampNonneg s1Raw
  let s2 := Iv48.clampNonneg (Iv48.sin t2Iv)
  let (s2f, c1_2) := Iv48.sinCosIv t2Full
  let (s2_0, c2_0) := Iv48.sinCosIv (Iv48.scale2 b.x)
  let (s2_1, c2_1) := Iv48.sinCosIv (Iv48.scale2 b.y)
  let (s2_2, c2_2) := Iv48.sinCosIv (Iv48.scale2 t2Full)
  let s0sq := Iv48.sq s0
  let s1sq := Iv48.sq s1
  let s2sq := Iv48.sq s2
  let s2fsq := Iv48.sq s2f
  let area2 := Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2)
  let area2f := Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2f)
  { box := b, s0, s1, s2, s0sq, s1sq, s2sq, area2, s2f, s2fsq, area2f
    c2_0, s2_0, c1_0, c2_1, s2_1, c1_1, c2_2, s2_2, c1_2 }

def piGrid16_48 : Int64 :=
  let r := (piHi48.toUInt64 % (16 : UInt64)).toInt64
  if r == (0 : Int64) then piHi48 else piHi48 + ((16 : Int64) - r)

def buildFaceGrid48Row (n i : Nat) : Nat → Array FaceCell48 → Array FaceCell48
  | 0, acc => acc
  | rem + 1, acc =>
    let j := n - rem - 1
    if i + j < n then
      let step := fdivPos64 piGrid16_48 (UInt64.ofNat n)
      let x0 := Int64.ofInt (Int.ofNat i) * step
      let x1 := min piHi48 (Int64.ofInt (Int.ofNat (i + 1)) * step)
      let y0 := Int64.ofInt (Int.ofNat j) * step
      let y1 := min piHi48 (Int64.ofInt (Int.ofNat (j + 1)) * step)
      let x1' := min x1 (piHi48 - y0)
      let y1' := min y1 (piHi48 - x0)
      let acc' := if x0 ≤ x1' && y0 ≤ y1' then acc.push (mkFaceCell48 ⟨⟨x0, x1'⟩, ⟨y0, y1'⟩⟩) else acc
      buildFaceGrid48Row n i rem acc'
    else buildFaceGrid48Row n i rem acc

def buildFaceGrid48Cols (n : Nat) : Nat → Array FaceCell48 → Array FaceCell48
  | 0, acc => acc
  | rem + 1, acc =>
    let i := n - rem - 1
    buildFaceGrid48Cols n rem (buildFaceGrid48Row n i n acc)

def faceCoarseGrid48 : Array FaceCell48 :=
  buildFaceGrid48Cols 16 16 (Array.emptyWithCapacity 136)

def faceGradComp48 (pk lk mk rhoIv rho2Iv c2 s2 c1 : Iv48) : Iv48 :=
  Iv48.add (Iv48.add pk (Iv48.mul rho2Iv (Iv48.add c2 (Iv48.mul lk s2)))) (Iv48.mul rhoIv (Iv48.mul mk c1))

def evalFacePtCAB48 (p : FaceIv48) (ax ay : Int64) : Iv48 × Iv48 × Iv48 :=
  let cIv := Iv48.add p.p2Pi (Iv48.add (Iv48.mul p.dp0 ⟨ax, ax⟩) (Iv48.mul p.dp1 ⟨ay, ay⟩))
  let t2 := Iv48.sub Iv48.pi ⟨ax + ay, ax + ay⟩
  let s0 := if ax == (0 : Int64) then Iv48.zero else (Iv48.sinCosPt ax).1
  let s1 := if ay == (0 : Int64) then Iv48.zero else (Iv48.sinCosPt ay).1
  let s2 := Iv48.sin t2
  let areaIv := Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2)
  let aIv := Iv48.add (Iv48.add (Iv48.add areaIv (Iv48.mul p.l0 (Iv48.sq s0)))
    (Iv48.mul p.l1 (Iv48.sq s1))) (Iv48.mul p.l2 (Iv48.sq s2))
  let bIv := Iv48.add (Iv48.add (Iv48.mul p.m0 s0) (Iv48.mul p.m1 s1)) (Iv48.mul p.m2 s2)
  (cIv, aIv, bIv)


/-- Certified upper bound of `H_f(t_0, π - t_0, ρ)` (or `(π - t_1, t_1, ρ)`) on `t_2 = 0`
    for `t_free ∈ tIv` and `u = ρ sin(t_free) ∈ [uLo, uHi]` (`0 ≤ uLo ≤ uHi`).
    Eliminates diagonal staircasing along `t_0 + t_1 = π` ridges in 1 box. -/
def hypEdge2Ok48 (p : FaceIv48) (bound48 : Int64) (tIv : Iv48) (pFix pFree : Iv48) (uLo uHi : Int64) : Bool :=
  let c0 := Iv48.add (Iv48.mul pFix Iv48.pi) (Iv48.mul (Iv48.sub pFree pFix) tIv)
  let lSum := Iv48.add p.l0 p.l1
  let mSum := Iv48.add p.m0 p.m1
  if !(c0.isValid && lSum.isValid && mSum.isValid && (0 : Int64) ≤ uLo && uLo ≤ uHi) then false
  else
    let uIv : Iv48 := ⟨uLo, uHi⟩
    let fLo := Iv48.add (Iv48.mul lSum (Iv48.sq ⟨uLo, uLo⟩)) (Iv48.mul mSum ⟨uLo, uLo⟩)
    let fHi := Iv48.add (Iv48.mul lSum (Iv48.sq ⟨uHi, uHi⟩)) (Iv48.mul mSum ⟨uHi, uHi⟩)
    if !(fLo.isValid && fHi.isValid) then false
    else
      let qMaxOpt : Option Int64 :=
        if lSum.hi < (0 : Int64) && (0 : Int64) ≤ mSum.lo then
          let gLo := Iv48.add mSum (Iv48.mul (Iv48.scale2 lSum) ⟨uLo, uLo⟩)
          let gHi := Iv48.add mSum (Iv48.mul (Iv48.scale2 lSum) ⟨uHi, uHi⟩)
          if gLo.isValid && gLo.hi ≤ (0 : Int64) then some fLo.hi
          else if gHi.isValid && (0 : Int64) ≤ gHi.lo then some fHi.hi
          else
            match Iv48.div (Iv48.sq mSum) (Iv48.scaleInt (-4) lSum) with
            | some v => if v.isValid then some (max (max fLo.hi fHi.hi) v.hi) else none
            | none => none
        else if (0 : Int64) ≤ lSum.lo then
          some (max fLo.hi fHi.hi)
        else if lSum.hi ≤ (0 : Int64) && mSum.hi ≤ (0 : Int64) then
          some fLo.hi
        else
          let qIv := Iv48.add (Iv48.mul lSum (Iv48.sq uIv)) (Iv48.mul mSum uIv)
          if qIv.isValid then some qIv.hi else none
      match qMaxOpt with
      | some qMax =>
        if c0.hi < NEG_LIM48 || LIM48 < c0.hi || qMax < NEG_LIM48 || LIM48 < qMax then false
        else c0.hi + qMax ≤ bound48
      | none => false
/-- Fast `Iv48` Face step with FACTORED Uniform-`ρ` Signed-MVT (eliminates `ρ²` cancellation at `(0,0)`!). -/
def faceStepWithTrig48 (p : FaceIv48) (bound48 : Int64) (b : Box2_48)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : Iv48) : StepRes Box2_48 :=
  let cIv := Iv48.add p.p2Pi (Iv48.add (Iv48.mul p.dp0 b.x) (Iv48.mul p.dp1 b.y))
  let aIv := Iv48.add (Iv48.add (Iv48.add area2 (Iv48.mul p.l0 s0sq)) (Iv48.mul p.l1 s1sq)) (Iv48.mul p.l2 s2sq)
  let bIv0 := Iv48.add (Iv48.add (Iv48.mul p.m0 s0) (Iv48.mul p.m1 s1)) (Iv48.mul p.m2 s2)
  -- Exact 3-corner `sin(π - t_i - t_j)` identities kill `s_k` dependency at ALL 3 triangle corners.
  let bF2 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m2 c1_1)) s0)
    (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m2 c1_0)) s1)
  let bF1 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m1 c1_2)) s0)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m1 c1_0)) s2)
  let bF0 := Iv48.add (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m0 c1_2)) s1)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m0 c1_1)) s2)
  let bIv := Iv48.inter (Iv48.inter bIv0 bF2) (Iv48.inter bF1 bF0)
  if !(cIv.isValid && aIv.isValid && bIv.isValid) then .split 0 b
  else
    let qm0Opt := Iv48.quadMax01Upper aIv bIv
    if qm0Opt.isNone then .split 0 b
    else if cIv.hi + qm0Opt.getD 0 ≤ bound48 then .ok
    else
    -- Factored derivative components: ∂H_f/∂t_k = dp_k + ρ² da_k + ρ db_k (shared by ρ=1 AND interior!)
    let da0 := Iv48.add c2_0 (Iv48.mul p.l0 s2_0)
    let da1 := Iv48.add c2_1 (Iv48.mul p.l1 s2_1)
    let da2 := Iv48.add c2_2 (Iv48.mul p.l2 s2_2)
    let daX := Iv48.sub da0 da2
    let daY := Iv48.sub da1 da2
    let db0 := Iv48.mul p.m0 c1_0
    let db1 := Iv48.mul p.m1 c1_1
    let db2 := Iv48.mul p.m2 c1_2
    let dbX := Iv48.sub db0 db2
    let dbY := Iv48.sub db1 db2
    -- Triangle directional-MVT at tied `p_max` corners `(0, π, 0)` and `(π, 0, 0)` (avoids infeasible `(ε, π)`!):
    -- On `t_0 + t_1 ≤ π`, `(t_0, t_1) - (0, π) = (t_0, -t_0 - t_2)` => `H_f ≤ H_f(0, π) = p_1 π` if `gx - gy ≤ 0 ∧ gy ≥ 0`.
    let atCorner0Pi := b.x.lo == (0 : Int64) && piHi48 ≤ b.y.hi && p.dp1.lo == (0 : Int64) && p.dp1.hi == (0 : Int64)
    let atCornerPi0 := piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) && p.dp0.lo == (0 : Int64) && p.dp0.hi == (0 : Int64)
    -- Branch ρ = 1 via Signed-MVT
    let gx1 := Iv48.add p.dp0 (Iv48.add daX dbX)
    let gy1 := Iv48.add p.dp1 (Iv48.add daY dbY)
    if !(gx1.isValid && gy1.isValid) then .split 0 b
    else
      let g101 := Iv48.add (Iv48.sub p.dp0 p.dp1) (Iv48.add (Iv48.sub da0 da1) (Iv48.sub db0 db1))
      let hyp1Ok :=
        (piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gy1.lo && hypEdge2Ok48 p bound48 b.x p.p1 p.p0 s0.lo s0.hi) ||
        (piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gx1.lo && hypEdge2Ok48 p bound48 b.y p.p0 p.p1 s1.lo s1.hi)
      let corner1Ok :=
        hyp1Ok ||
        (atCorner0Pi && g101.isValid && g101.hi ≤ (0 : Int64) && (0 : Int64) ≤ gy1.lo) ||
        (atCornerPi0 && g101.isValid && (0 : Int64) ≤ g101.lo && (0 : Int64) ≤ gx1.lo)
      let ax1 := Iv48.mvtAnchor b.x gx1
      let ay1 := Iv48.mvtAnchor b.y gy1
      let rx1 := Iv48.mvtRem b.x gx1 ax1
      let ry1 := Iv48.mvtRem b.y gy1 ay1
      let atExactCorner (ax ay rx ry : Int64) : Bool :=
        rx == (0 : Int64) && ry == (0 : Int64) &&
        ((ax == (0 : Int64) && ay == (0 : Int64)) ||
         (ax == (0 : Int64) && piHi48 ≤ ay && p.dp1.lo == (0 : Int64) && p.dp1.hi == (0 : Int64)) ||
         (piHi48 ≤ ax && ay == (0 : Int64) && p.dp0.lo == (0 : Int64) && p.dp0.hi == (0 : Int64)))
      let ok1 := rx1 != OVERFLOW48 && ry1 != OVERFLOW48
      let (rho1Res, pt1Cache) : UInt8 × Option (Iv48 × Iv48 × Iv48) :=
        if corner1Ok || (ok1 && atExactCorner ax1 ay1 rx1 ry1) then
          (0, none)
        else
          let pt1@(ca1, aa1, ba1) := evalFacePtCAB48 p ax1 ay1
          let v1a := Iv48.add (Iv48.add ca1 aa1) ba1
          if ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48 then (0, some pt1)
          else
            let feas1 := (0 : Int64) ≤ ax1 && (0 : Int64) ≤ ay1 && ax1 + ay1 ≤ piLo48 &&
                         (!p.ordered || (ax1 ≤ ay1 && ax1 + ay1 + ay1 ≤ piLo48))
            if feas1 && v1a.isValid && bound48 + (2 : Int64) < v1a.lo then (1, none) else (2, none)
      if rho1Res == 1 then .refute
      else if rho1Res == 2 then
        let ax := if le128U (Iv48.splitScore b.y gy1) (Iv48.splitScore b.x gx1) then 0 else 1
        .split ax b
      else
        -- Interior branch ρ* ∈ (0, 1): FACTORED Uniform-ρ Signed-MVT (no 1/a & no ρ² cancellation!)
        let needInt := !p.noInt && aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi &&
                       (Iv48.add bIv (Iv48.scale2 aIv)).lo < (0 : Int64)
        if !needInt then .ok
        else
          let algCap := min (-aIv.lo) (cdivPos64 bIv.hi 2)
          if cIv.hi + algCap ≤ bound48 then .ok
          else
            let aFull := Iv48.add (Iv48.add (Iv48.add area2f (Iv48.mul p.l0 s0sq)) (Iv48.mul p.l1 s1sq)) (Iv48.mul p.l2 s2fsq)
            let bFull := Iv48.add (Iv48.add (Iv48.mul p.m0 s0) (Iv48.mul p.m1 s1)) (Iv48.mul p.m2 s2f)
            let rhoBox : Iv48 :=
              if aFull.isValid && bFull.isValid && aFull.hi < (0 : Int64) then
                match Iv48.div (Iv48.neg bFull) (Iv48.scale2 aFull) with
                | some r => Iv48.clamp r 0 S48
                | none => Iv48.unit01
              else Iv48.unit01
            let rho2Box := Iv48.sq rhoBox
            let gxi := Iv48.add p.dp0 (Iv48.add (Iv48.mul rho2Box daX) (Iv48.mul rhoBox dbX))
            let gyi := Iv48.add p.dp1 (Iv48.add (Iv48.mul rho2Box daY) (Iv48.mul rhoBox dbY))
            if !(gxi.isValid && gyi.isValid) then .split 0 b
            else
              let gi01 := Iv48.add (Iv48.sub p.dp0 p.dp1)
                (Iv48.add (Iv48.mul rho2Box (Iv48.sub da0 da1)) (Iv48.mul rhoBox (Iv48.sub db0 db1)))
              let hypIOk :=
                (piHi48 ≤ b.x.lo + b.y.hi && (0 : Int64) ≤ gyi.lo && hypEdge2Ok48 p bound48 b.x p.p1 p.p0 0 s0.hi) ||
                (piHi48 ≤ b.x.hi + b.y.lo && (0 : Int64) ≤ gxi.lo && hypEdge2Ok48 p bound48 b.y p.p0 p.p1 0 s1.hi)
              let cornerIOk :=
                hypIOk ||
                (atCorner0Pi && gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
                (atCornerPi0 && gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)
              let axi := Iv48.mvtAnchor b.x gxi
              let ayi := Iv48.mvtAnchor b.y gyi
              let rxi := Iv48.mvtRem b.x gxi axi
              let ryi := Iv48.mvtRem b.y gyi ayi
              let oki := rxi != OVERFLOW48 && ryi != OVERFLOW48
              if cornerIOk || (oki && atExactCorner axi ayi rxi ryi) then
                .ok
              else
                let (cai, aai, bai) :=
                  match pt1Cache with
                  | some pt1 => if axi == ax1 && ayi == ay1 then pt1 else evalFacePtCAB48 p axi ayi
                  | none => evalFacePtCAB48 p axi ayi
                let okQmI := oki && cai.isValid && aai.isValid && bai.isValid &&
                  match Iv48.quadMax01Upper aai bai with
                  | some qm => Iv48.sum4Le48 cai.hi qm rxi ryi bound48
                  | none => false
                if okQmI then .ok
                else
                  let feasI := (0 : Int64) ≤ axi && (0 : Int64) ≤ ayi && axi + ayi ≤ piLo48 &&
                               (!p.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ piLo48)) &&
                               aai.isValid && bai.isValid && cai.isValid &&
                               aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
                               (Iv48.add bai (Iv48.scale2 aai)).hi ≤ (0 : Int64)
                  if feasI then
                    match Iv48.div (Iv48.sq bai) (Iv48.scale4 aai) with
                    | some qt =>
                      let vinta := Iv48.sub cai qt
                      if vinta.isValid && bound48 + (2 : Int64) < vinta.lo then .refute
                      else
                        let ax := if le128U (Iv48.splitScore b.y gyi) (Iv48.splitScore b.x gxi) then 0 else 1
                        .split ax b
                    | none =>
                      let ax := if le128U (Iv48.splitScore b.y gyi) (Iv48.splitScore b.x gxi) then 0 else 1
                      .split ax b
                  else
                    let ax := if le128U (Iv48.splitScore b.y gyi) (Iv48.splitScore b.x gxi) then 0 else 1
                    .split ax b

def faceStepBox48TailGen (p : FaceIv48) (bound48 : Int64) (b' : Box2_48) (t2Full : Iv48)
    (sc0 sc1 sc2 : Iv48 × Iv48 × Iv48 × Iv48) : StepRes Box2_48 :=
  let t2In := (0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ piHi48
  let (s0Raw, c1_0, s2_0, c2_0) := sc0
  let (s1Raw, c1_1, s2_1, c2_1) := sc1
  let (s2f, c1_2, s2_2, c2_2) := sc2
  let s0 := Iv48.clampNonneg s0Raw
  let s1 := Iv48.clampNonneg s1Raw
  let s2 := Iv48.clampNonneg (if t2In then s2f else Iv48.sin (Iv48.clamp t2Full 0 piHi48))
  let s0sq := Iv48.sq s0
  let s1sq := Iv48.sq s1
  let s2sq := Iv48.sq s2
  let area2 := Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2)
  let cIv := Iv48.add p.p2Pi (Iv48.add (Iv48.mul p.dp0 b'.x) (Iv48.mul p.dp1 b'.y))
  let aIv := Iv48.add (Iv48.add (Iv48.add area2 (Iv48.mul p.l0 s0sq)) (Iv48.mul p.l1 s1sq)) (Iv48.mul p.l2 s2sq)
  let bIv0 := Iv48.add (Iv48.add (Iv48.mul p.m0 s0) (Iv48.mul p.m1 s1)) (Iv48.mul p.m2 s2)
  let bF2 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m2 c1_1)) s0)
    (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m2 c1_0)) s1)
  let bF1 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m1 c1_2)) s0)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m1 c1_0)) s2)
  let bF0 := Iv48.add (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m0 c1_2)) s1)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m0 c1_1)) s2)
  let bIv := Iv48.inter (Iv48.inter bIv0 bF2) (Iv48.inter bF1 bF0)
  let okNat48 :=
    if cIv.isValid && aIv.isValid && bIv.isValid then
      match Iv48.quadMax01Upper aIv bIv with
      | some qm => cIv.hi + qm ≤ bound48
      | none => false
    else false
  if okNat48 then .ok
  else
    let s2fsq := if t2In then s2sq else Iv48.sq s2f
    let area2f := if t2In then area2 else Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2f)
    faceStepWithTrig48 p bound48 b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
      c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2

def faceStepBox48Tail (p : FaceIv48) (bound48 : Int64) (b' : Box2_48) : StepRes Box2_48 :=
  let t2Full := Iv48.sub Iv48.pi (Iv48.add b'.x b'.y)
  faceStepBox48TailGen p bound48 b' t2Full
    (Iv48.sinCosWithDoubleIv b'.x)
    (Iv48.sinCosWithDoubleIv b'.y)
    (Iv48.sinCosWithDoubleIv t2Full)

def faceStepBox48 (p : FaceIv48) (bound48 : Int64) (b : Box2_48) : StepRes Box2_48 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo then .ok
  else
    let x0 := max (0 : Int64) b.x.lo
    let y0 := max (0 : Int64) b.y.lo
    let x1 := min b.x.hi (piHi48 - y0)
    let y1 := min b.y.hi (piHi48 - x0)
    if x1 < x0 || y1 < y0 then .ok
    else if p.ordered && (y1 < x0 || piHi48 < x0 + y0 + y0) then .ok
    else
      let (x0', x1', y0', y1') :=
        if p.ordered then
          let y0a := max y0 x0
          let x1a := min x1 (min y1 (piHi48 - y0a - y0a))
          let y1a := min y1 (cdivPos64 (piHi48 - x0) 2)
          (x0, x1a, y0a, y1a)
        else (x0, x1, y0, y1)
      if x1' < x0' || y1' < y0' then .ok
      else faceStepBox48Tail p bound48 ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩

/-- Returns `0` = ok, `1` = refuted, `2` = inconclusive (needs fallback). -/
def worklist2_48 (step : Box2_48 → StepRes Box2_48) : Nat → List (Nat × Box2_48) → UInt8
  | _, [] => 0
  | 0, _ => 2
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist2_48 step fuel rest
    | .refute => 1
    | .split ax b' =>
      if d == 0 then 2
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        if wx ≤ (1 : Int64) && wy ≤ (1 : Int64) then 2
        else
          let useX := if ax == 0 then wx > (1 : Int64) else wy ≤ (1 : Int64)
          let (b1, b2) := if useX then
            let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
          else
            let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
          worklist2_48 step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

def faceCoarseSweep48Aux (grid : Array FaceCell48) (p : FaceIv48) (bound48 : Int64) (maxDepth maxBoxes : Nat) :
    Nat → Nat → UInt8
  | 0, _ => 0
  | rem + 1, i =>
    if h : i < grid.size then
      let c := grid[i]
      let skip := p.ordered && (c.box.y.hi < c.box.x.lo || piHi48 < c.box.x.lo + c.box.y.lo + c.box.y.lo)
      if skip then faceCoarseSweep48Aux grid p bound48 maxDepth maxBoxes rem (i + 1)
      else
        let cIv := Iv48.add p.p2Pi (Iv48.add (Iv48.mul p.dp0 c.box.x) (Iv48.mul p.dp1 c.box.y))
        let aIv := Iv48.add (Iv48.add (Iv48.add c.area2 (Iv48.mul p.l0 c.s0sq)) (Iv48.mul p.l1 c.s1sq)) (Iv48.mul p.l2 c.s2sq)
        let bIv0 := Iv48.add (Iv48.add (Iv48.mul p.m0 c.s0) (Iv48.mul p.m1 c.s1)) (Iv48.mul p.m2 c.s2)
        let bF2 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m2 c.c1_1)) c.s0)
          (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m2 c.c1_0)) c.s1)
        let bF1 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m1 c.c1_2)) c.s0)
          (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m1 c.c1_0)) c.s2)
        let bF0 := Iv48.add (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m0 c.c1_2)) c.s1)
          (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m0 c.c1_1)) c.s2)
        let bIv := Iv48.inter (Iv48.inter bIv0 bF2) (Iv48.inter bF1 bF0)
        let okNat48 :=
          if cIv.isValid && aIv.isValid && bIv.isValid then
            match Iv48.quadMax01Upper aIv bIv with
            | some qm => cIv.hi + qm ≤ bound48
            | none => false
          else false
        if okNat48 then
          faceCoarseSweep48Aux grid p bound48 maxDepth maxBoxes rem (i + 1)
        else
          match faceStepWithTrig48 p bound48 c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2
                  c.s2f c.s2fsq c.area2f c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
          | .ok => faceCoarseSweep48Aux grid p bound48 maxDepth maxBoxes rem (i + 1)
          | .refute => 1
          | .split ax b' =>
            let (b1, b2) := if ax == 0 then
              let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
            else
              let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
            let r := worklist2_48 (faceStepBox48 p bound48) maxBoxes [(maxDepth, b1), (maxDepth, b2)]
            if r == 0 then faceCoarseSweep48Aux grid p bound48 maxDepth maxBoxes rem (i + 1)
            else r
    else 0

def faceCoarseSweep48 (p : FaceIv48) (bound48 : Int64) (maxDepth maxBoxes : Nat) : UInt8 :=
  faceCoarseSweep48Aux faceCoarseGrid48 p bound48 maxDepth maxBoxes faceCoarseGrid48.size 0

/-! #### Fast `Iv48` Boundary Oracle (`C_ORD`, `C_CUT`, `C_ADJ`, `C_LEAF`, `C_E2`) -/

structure SBetaPt48 where
  sx : Iv48
  cx : Iv48
  s : Iv48
  beta : Iv48
  deriving Inhabited

structure SBetaIv48 where
  s : Iv48
  beta : Iv48
  dsdx : Iv48
  dbdx : Iv48

/-- Precomputed completed-square quadratic coefficients `a x² + b x = a (x + shift)² - vert`
(eliminates `32` `invPos48` calls per boundary box!). -/
structure QuadCoeff48 where
  a : Iv48
  b : Iv48
  hasComp : Bool
  shift : Iv48
  vert : Iv48

def mkQuadCoeff48 (a b : Iv48) : QuadCoeff48 :=
  if a.isValid && b.isValid && ((0 : Int64) < a.lo || a.hi < (0 : Int64)) then
    match Iv48.div b (Iv48.scale2 a), Iv48.div (Iv48.sq b) (Iv48.scale4 a) with
    | some sh, some vt => ⟨a, b, true, sh, vt⟩
    | _, _ => ⟨a, b, false, Iv48.zero, Iv48.zero⟩
  else ⟨a, b, false, Iv48.zero, Iv48.zero⟩

@[inline] def QuadCoeff48.eval (q : QuadCoeff48) (x : Iv48) : Iv48 :=
  let naive := Iv48.add (Iv48.mul q.a (Iv48.sq x)) (Iv48.mul q.b x)
  if !naive.isValid then Iv48.bad
  else if q.hasComp then
    Iv48.inter naive (Iv48.sub (Iv48.mul q.a (Iv48.sq (Iv48.add x q.shift))) q.vert)
  else naive

@[inline] def QuadCoeff48.evalPt (q : QuadCoeff48) (x : Iv48) : Iv48 :=
  Iv48.add (Iv48.mul q.a (Iv48.sq x)) (Iv48.mul q.b x)

structure BoundaryIv48 where
  Q : Iv48
  Q2p1 : Iv48
  twoQ : Iv48
  alpha : Iv48
  dMax : Iv48
  sMax : Iv48
  L : Iv48
  pi : Iv48
  pj : Iv48
  lx : Iv48
  le : Iv48
  p1i : Iv48
  p1j : Iv48
  p2i : Iv48
  p2j : Iv48
  wi : Iv48
  wj : Iv48
  qPhiI : QuadCoeff48
  qPhiJ : QuadCoeff48
  qEdge : QuadCoeff48
  enforceLo : Bool
  cutMult : Nat
  lMaxSq : Iv48
  negPiPi : Iv48
  negPjPi : Iv48
  pMin : Iv48
  dpJI : Iv48
  dpIJ : Iv48
  cutTermLo : Int64
  cutTermHi : Int64
  dMaxGrid : Int64
  isN30Q : Bool
  symPhi : Bool
  corner2AlphaOk : Bool
  valid : Bool

def toBoundaryIv48 (p : BoundaryIv) (corner2AlphaOk : Bool := false) : BoundaryIv48 :=
  let Q := Iv48.ofFixedIv p.Q
  let Q2p1 := Iv48.ofFixedIv p.Q2p1
  let twoQ := Iv48.ofFixedIv p.twoQ
  let alpha := Iv48.ofFixedIv p.alpha
  let dMax := Iv48.ofFixedIv p.dMax
  let sMax := Iv48.ofFixedIv p.sMax
  let L := Iv48.ofFixedIv p.L
  let pi := Iv48.ofFixedIv p.pi
  let pj := Iv48.ofFixedIv p.pj
  let lx := Iv48.ofFixedIv p.lx
  let le := Iv48.ofFixedIv p.le
  let p1i := Iv48.ofFixedIv p.p1i
  let p1j := Iv48.ofFixedIv p.p1j
  let p2i := Iv48.ofFixedIv p.p2i
  let p2j := Iv48.ofFixedIv p.p2j
  let wi := Iv48.ofFixedIv p.wi
  let wj := Iv48.ofFixedIv p.wj
  let lMaxSq := Iv48.ofFixedIv p.lMaxSq
  let negPiPi := Iv48.ofFixedIv p.negPiPi
  let negPjPi := Iv48.ofFixedIv p.negPjPi
  let pMin := Iv48.ofFixedIv p.pMin
  let dpJI := Iv48.ofFixedIv p.dpJI
  let dpIJ := Iv48.ofFixedIv p.dpIJ
  let dGrid := if dMax.isValid then
    let r := (dMax.hi.toUInt64 % (2048 : UInt64)).toInt64
    if r == (0 : Int64) then dMax.hi else dMax.hi + ((2048 : Int64) - r)
  else 0
  let cmOk := p.cutMult ≤ 1000 &&
              alpha.isValid && (0 : Int64) ≤ alpha.lo &&
              Int.ofNat (2 + p.cutMult) * alpha.hi.toInt ≤ 2305843009213693952
  let cm64 := if cmOk then Int64.ofInt (Int.ofNat p.cutMult) else (0 : Int64)
  let ok := Q.isValid && Q2p1.isValid && twoQ.isValid && alpha.isValid && dMax.isValid && sMax.isValid &&
            L.isValid && pi.isValid && pj.isValid && lx.isValid && le.isValid &&
            p1i.isValid && p1j.isValid && p2i.isValid && p2j.isValid && wi.isValid && wj.isValid &&
            lMaxSq.isValid && negPiPi.isValid && negPjPi.isValid && pMin.isValid && dpJI.isValid && dpIJ.isValid &&
            dGrid ≤ piLo48 && cmOk
  { Q, Q2p1, twoQ, alpha, dMax, sMax, L, pi, pj, lx, le, p1i, p1j, p2i, p2j, wi, wj
    qPhiI := mkQuadCoeff48 p2i p1i, qPhiJ := mkQuadCoeff48 p2j p1j
    qEdge := mkQuadCoeff48 (Iv48.neg lx) (Iv48.neg le)
    enforceLo := p.enforceLo, cutMult := p.cutMult, lMaxSq, negPiPi, negPjPi, pMin, dpJI, dpIJ
    cutTermLo := cm64 * alpha.lo, cutTermHi := cm64 * alpha.hi, dMaxGrid := dGrid
    isN30Q := p.isN30Q, symPhi := p.symPhi, corner2AlphaOk := corner2AlphaOk, valid := ok }

def evalSBetaPt48Raw (qIv q2p1 twoQ alphaIv : Iv48) (x : Int64) : Option SBetaPt48 :=
  if x == (0 : Int64) then
    some ⟨Iv48.zero, Iv48.one, Iv48.sub qIv Iv48.one, Iv48.zero⟩
  else
    let (sx, cx) := Iv48.sinCosPt x
    let s2 := Iv48.clampNonneg (Iv48.sub q2p1 (Iv48.mul twoQ cx))
    match Iv48.sqrt s2 with
    | none => none
    | some sIv =>
      match Iv48.div sx (Iv48.sub qIv cx) with
      | none => none
      | some ratio =>
        let betaIv := Iv48.clamp (Iv48.atan ratio) 0 alphaIv.hi
        if betaIv.isValid then some ⟨sx, cx, sIv, betaIv⟩ else none

structure N30SBetaCache48 where
  step : Int64
  dGrid : Int64
  dMaxHi : Int64
  dMaxPt : SBetaPt48
  pts : Array SBetaPt48

def buildN30SBeta48Aux (qIv q2p1 twoQ alphaIv : Iv48) (step : Int64) :
    Nat → Nat → Array SBetaPt48 → Array SBetaPt48
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let x := Int64.ofInt (Int.ofNat k) * step
    let pt := match evalSBetaPt48Raw qIv q2p1 twoQ alphaIv x with
      | some v => v
      | none => default
    buildN30SBeta48Aux qIv q2p1 twoQ alphaIv step rem (k + 1) (acc.push pt)

def n30SBetaCache48 : N30SBetaCache48 :=
  match n30ScaleConsts with
  | none => ⟨1, 0, 0, default, #[]⟩
  | some sc =>
    let qIv := Iv48.ofFixedIv sc.qIv
    let q2p1 := Iv48.ofFixedIv sc.q2p1
    let twoQ := Iv48.ofFixedIv sc.twoQ
    let alphaIv := Iv48.ofFixedIv sc.alphaIv
    let dMaxIv := Iv48.ofFixedIv sc.dMaxIv
    let r := (dMaxIv.hi.toUInt64 % (2048 : UInt64)).toInt64
    let dGrid := if r == (0 : Int64) then dMaxIv.hi else dMaxIv.hi + ((2048 : Int64) - r)
    let step := fdivPos64 dGrid 2048
    let pts := buildN30SBeta48Aux qIv q2p1 twoQ alphaIv step 2049 0 (Array.emptyWithCapacity 2049)
    let dMaxPt := match evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi with
      | some v => v
      | none => default
    ⟨step, dGrid, dMaxIv.hi, dMaxPt, pts⟩

@[inline] def evalSBetaPt48 (p : BoundaryIv48) (x : Int64) : Option SBetaPt48 :=
  if p.isN30Q then
    if x == n30SBetaCache48.dMaxHi then some n30SBetaCache48.dMaxPt
    else if (0 : Int64) ≤ x && x ≤ n30SBetaCache48.dGrid &&
       (x.toUInt64 % n30SBetaCache48.step.toUInt64 == (0 : UInt64)) then
      let k := (x.toUInt64 / n30SBetaCache48.step.toUInt64).toNat
      if hk : k < n30SBetaCache48.pts.size then some n30SBetaCache48.pts[k]
      else evalSBetaPt48Raw p.Q p.Q2p1 p.twoQ p.alpha x
    else
      evalSBetaPt48Raw p.Q p.Q2p1 p.twoQ p.alpha x
  else
    evalSBetaPt48Raw p.Q p.Q2p1 p.twoQ p.alpha x

def evalSBetaIv48 (p : BoundaryIv48) (xIv : Iv48) : Option SBetaIv48 :=
  if !xIv.isValid || xIv.lo < (0 : Int64) || piLo48 < xIv.hi then none
  else if xIv.lo == xIv.hi then
    match evalSBetaPt48 p xIv.lo with
    | none => none
    | some pt =>
      let s2 := Iv48.sq pt.s
      match Iv48.div (Iv48.mul p.Q pt.sx) pt.s,
            Iv48.div (Iv48.sub (Iv48.mul p.Q pt.cx) Iv48.one) s2 with
      | some dsdx, some dbdx => some ⟨pt.s, pt.beta, dsdx, dbdx⟩
      | _, _ => none
  else
    match evalSBetaPt48 p xIv.lo, evalSBetaPt48 p xIv.hi with
    | some pa, some pb =>
      let sIv : Iv48 := ⟨pa.s.lo, pb.s.hi⟩
      let betaLo := min pa.beta.lo pb.beta.lo
      let betaHi := if xIv.hi ≤ p.dMax.lo then pb.beta.hi else p.alpha.hi
      let betaIv : Iv48 := ⟨max (0 : Int64) betaLo, min p.alpha.hi betaHi⟩
      let sx : Iv48 := if xIv.hi ≤ halfPiLo48 then ⟨pa.sx.lo, pb.sx.hi⟩ else Iv48.sin xIv
      let cx : Iv48 := ⟨pb.cx.lo, pa.cx.hi⟩
      let s2 := Iv48.clampNonneg (Iv48.sub p.Q2p1 (Iv48.mul p.twoQ cx))
      match Iv48.div (Iv48.mul p.Q sx) sIv,
            Iv48.div (Iv48.sub (Iv48.mul p.Q cx) Iv48.one) s2 with
      | some dsdx, some dbdx => some ⟨sIv, betaIv, dsdx, dbdx⟩
      | _, _ => none
    | _, _ => none

/-- Strictly LAZY 3-branch `η` evaluator: computes ONLY ONE `Iv48.div` + `Iv48.atan` per box
(prefers Branch 3 when `|dxi| ≤ dyi`, and falls through on `div = none` without eager evaluation!). -/
def evalEtaBranch48 (dxi dxj dyi dyj r2 : Iv48) : Nat × Iv48 :=
  if !((0 : Int64) < r2.lo) then (0, ⟨0, piHi48⟩)
  else if (0 : Int64) < dyi.lo && dxi.absMaxU ≤ dyi.lo.toUInt64 then
    match Iv48.div dxi dyi with
    | some q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 piHi48)
    | none =>
      if (0 : Int64) < dxi.lo then
        match Iv48.div dyi dxi with
        | some q => (1, Iv48.clamp (Iv48.atan q) 0 piHi48)
        | none => (0, ⟨0, piHi48⟩)
      else if (0 : Int64) < dxj.lo then
        match Iv48.div dyj dxj with
        | some q => (2, Iv48.clamp (Iv48.atan q) 0 piHi48)
        | none => (0, ⟨0, piHi48⟩)
      else (0, ⟨0, piHi48⟩)
  else if (0 : Int64) < dxi.lo then
    match Iv48.div dyi dxi with
    | some q => (1, Iv48.clamp (Iv48.atan q) 0 piHi48)
    | none =>
      if (0 : Int64) < dyi.lo then
        match Iv48.div dxi dyi with
        | some q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 piHi48)
        | none => (0, ⟨0, piHi48⟩)
      else if (0 : Int64) < dxj.lo then
        match Iv48.div dyj dxj with
        | some q => (2, Iv48.clamp (Iv48.atan q) 0 piHi48)
        | none => (0, ⟨0, piHi48⟩)
      else (0, ⟨0, piHi48⟩)
  else if (0 : Int64) < dxj.lo then
    match Iv48.div dyj dxj with
    | some q => (2, Iv48.clamp (Iv48.atan q) 0 piHi48)
    | none =>
      if (0 : Int64) < dyi.lo then
        match Iv48.div dxi dyi with
        | some q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 piHi48)
        | none => (0, ⟨0, piHi48⟩)
      else (0, ⟨0, piHi48⟩)
  else if (0 : Int64) < dyi.lo then
    match Iv48.div dxi dyi with
    | some q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 piHi48)
    | none => (0, ⟨0, piHi48⟩)
  else (0, ⟨0, piHi48⟩)

/-- Fused natural upper-bound check (`nat1` + `nat2` sharing `scIv`, `halfProd`, `phiI`, `phiJ`, `psiI`, `psiJ`!). -/
def boundaryNatOk48 (p : BoundaryIv48) (bound48 : Int64)
    (si sj bi bj dIv r2cl ell : Iv48) (branch : Nat) (etaIv : Iv48) : Bool :=
  let scIv := Iv48.sincIv dIv
  let halfProd := Iv48.half (Iv48.mul (Iv48.mul si sj) scIv)
  let phiI := p.qPhiI.eval si
  let phiJ := p.qPhiJ.eval sj
  let psiI := Iv48.mul p.wi (Iv48.sub bi p.alpha)
  let psiJ := Iv48.mul p.wj (Iv48.sub bj p.alpha)
  let phiPsi := Iv48.add (Iv48.sub phiI phiJ) (Iv48.add psiI psiJ)
  let evalWith (dCoeff0 edge : Iv48) : Bool :=
    let angMinusArea :=
      if branch == 2 then
        Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pi) dCoeff0) dIv) p.negPiPi)
          (Iv48.mul p.dpIJ etaIv)
      else
        Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pj) dCoeff0) dIv) p.negPjPi)
          (Iv48.mul p.dpJI etaIv)
    let tot := Iv48.add (Iv48.add angMinusArea edge) phiPsi
    tot.isValid && tot.hi ≤ bound48
  if evalWith halfProd (p.qEdge.eval ell) then true
  else if (0 : Int64) < p.le.lo then
    let (leEff, edgeLx) :=
      if (0 : Int64) ≤ p.lx.lo then
        (p.le, Iv48.mul (Iv48.neg p.lx) (Iv48.quarter r2cl))
      else
        (Iv48.add p.le (Iv48.mul ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩), Iv48.zero)
    if leEff.isValid && (0 : Int64) < leEff.lo then
      let sincHalf : Iv48 := ⟨Iv48.sincLo (cdivPos64 dIv.hi 2), S48⟩
      let sqrtSiSj := match Iv48.sqrt (Iv48.mul si sj) with | some v => v | none => Iv48.zero
      let leFactor := Iv48.half (Iv48.mul leEff (Iv48.mul sqrtSiSj sincHalf))
      if evalWith (Iv48.add halfProd leFactor) edgeLx then true
      else if p.symPhi then
        -- Symmetric-`φ` Cauchy-Schwarz `(3/5, 4/5)`: if `|φ'(s)| ≤ (3/10) le_eff` on `hull(si, sj)`,
        -- then `φ(s_i) - φ(s_j) - (3/10) le_eff |s_i - s_j| ≤ 0`, eliminating diagonal dependency.
        let sHull := Iv48.hull si sj
        let phi' := Iv48.add p.p1i (Iv48.mul (Iv48.scale2 p.p2i) sHull)
        let cap := fdivPos64 ((3 : Int64) * leEff.lo) 10
        if phi'.isValid && phi'.absMaxU ≤ cap.toUInt64 then
          let leFactor45 := Iv48.divPosU64 (Iv48.scale4 leFactor) 5
          let dCoeffSym := Iv48.add halfProd leFactor45
          let angSym :=
            if branch == 2 then
              Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pi) dCoeffSym) dIv) p.negPiPi)
                (Iv48.mul p.dpIJ etaIv)
            else
              Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pj) dCoeffSym) dIv) p.negPjPi)
                (Iv48.mul p.dpJI etaIv)
          let totSym := Iv48.add (Iv48.add angSym edgeLx) (Iv48.add psiI psiJ)
          totSym.isValid && totSym.hi ≤ bound48
        else false
      else false
    else false
  else false

/-- 0-slack `D_max` corner domination lemma (sound whenever `checkBoundaryDiag` already proved
`F_diag(D_max) ≤ bound`): supports BOTH direct `phi_i' ≥ 0, -phi_j' ≥ 0` AND Cauchy-Schwarz
`(3/5, 4/5)` linear-shift `-le_eff * ell ≤ -t*(s_i - s_j) - (4/5)*le_eff*√(s_i s_j) sin(δ/2)`
(`|t| ≤ (3/10) le_eff`), leaving `F_diag` invariant while fixing opposite-sign `-phi_j'`. -/
def dMaxCornerDomOk48 (p : BoundaryIv48) (bx by_ : Iv48) (bi bj : SBetaIv48) (dIv r2cl ell : Iv48) : Bool :=
  -- Zero-overhead gate: only run near `(D_max, D_max, 0)`.
  if !(p.dMax.hi - bx.hi < (S48 >>> (4 : Int64)) && p.dMax.hi - by_.hi < (S48 >>> (4 : Int64)) &&
       dIv.lo < (S48 >>> (4 : Int64))) then false
  else
    -- Since `β(x) ≤ α` identically for all `x ∈ [0, D_max]`, `w_k ≥ 0` directly implies `w_k * (β - α) ≤ 0`.
    let psiIOk := (0 : Int64) ≤ p.wi.lo ||
      (let v := Iv48.mul p.wi (Iv48.sub bi.beta p.alpha); v.isValid && v.hi ≤ (0 : Int64))
    let psiJOk := (0 : Int64) ≤ p.wj.lo ||
      (let v := Iv48.mul p.wj (Iv48.sub bj.beta p.alpha); v.isValid && v.hi ≤ (0 : Int64))
    if !(psiIOk && psiJOk) then false
    else
      let sRangeI : Iv48 := ⟨bi.s.lo, p.sMax.hi⟩
      let sRangeJ : Iv48 := ⟨bj.s.lo, p.sMax.hi⟩
      let phiI' := Iv48.add p.p1i (Iv48.mul (Iv48.scale2 p.p2i) sRangeI)
      let negPhiJ' := Iv48.neg (Iv48.add p.p1j (Iv48.mul (Iv48.scale2 p.p2j) sRangeJ))
      if !(phiI'.isValid && negPhiJ'.isValid && (0 : Int64) ≤ phiI'.lo + negPhiJ'.lo) then false
      else
        let scIv := Iv48.sincIv dIv
        let halfProd := Iv48.half (Iv48.mul (Iv48.mul bi.s bj.s) scIv)
        let directMono := (0 : Int64) ≤ phiI'.lo && (0 : Int64) ≤ negPhiJ'.lo
        if (0 : Int64) < p.le.lo then
          let (leEff, edgeLx) :=
            if (0 : Int64) ≤ p.lx.lo then
              (p.le, Iv48.mul (Iv48.neg p.lx) (Iv48.quarter r2cl))
            else
              (Iv48.add p.le (Iv48.mul ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩), Iv48.zero)
          if leEff.isValid && (0 : Int64) < leEff.lo && edgeLx.isValid && edgeLx.hi ≤ (0 : Int64) then
            let sincHalf : Iv48 := ⟨Iv48.sincLo (cdivPos64 dIv.hi 2), S48⟩
            let sqrtSiSj := match Iv48.sqrt (Iv48.mul bi.s bj.s) with | some v => v | none => Iv48.zero
            let leFactor := Iv48.half (Iv48.mul leEff (Iv48.mul sqrtSiSj sincHalf))
            if directMono then
              let dSlope := Iv48.sub (Iv48.add p.L p.pMin) (Iv48.add halfProd leFactor)
              dSlope.isValid && dSlope.hi ≤ (0 : Int64)
            else
              -- Cauchy-Schwarz `(3/5)^2 + (4/5)^2 = 1`: shift `t ∈ [-cap, cap]` with `cap = ⌊3 * leEff.lo / 10⌋`
              let cap := fdivPos64 ((3 : Int64) * leEff.lo) 10
              if -cap ≤ phiI'.lo && -cap ≤ negPhiJ'.lo then
                let leFactor45 := Iv48.divPosU64 (Iv48.scale4 leFactor) 5
                let dSlope := Iv48.sub (Iv48.add p.L p.pMin) (Iv48.add halfProd leFactor45)
                dSlope.isValid && dSlope.hi ≤ (0 : Int64)
              else false
          else if directMono then
            let edgeRem := p.qEdge.eval ell
            let dSlope := Iv48.sub (Iv48.add p.L p.pMin) halfProd
            dSlope.isValid && edgeRem.isValid && dSlope.hi ≤ (0 : Int64) && edgeRem.hi ≤ (0 : Int64)
          else false
        else if directMono then
          let edgeRem := p.qEdge.eval ell
          let dSlope := Iv48.sub (Iv48.add p.L p.pMin) halfProd
          dSlope.isValid && edgeRem.isValid && dSlope.hi ≤ (0 : Int64) && edgeRem.hi ≤ (0 : Int64)
        else false

def evalBoundaryObjPt48 (p : BoundaryIv48)
    (si sj bi bj dIv sd ell : Iv48) (branch : Nat) (etaIv : Iv48) : Iv48 :=
  let area := Iv48.half (Iv48.mul (Iv48.mul si sj) sd)
  let ang :=
    if branch == 2 then
      Iv48.add (Iv48.add (Iv48.mul (Iv48.add p.L p.pi) dIv) p.negPiPi) (Iv48.mul p.dpIJ etaIv)
    else
      Iv48.add (Iv48.add (Iv48.mul (Iv48.add p.L p.pj) dIv) p.negPjPi) (Iv48.mul p.dpJI etaIv)
  let edge := p.qEdge.evalPt ell
  let phiI := p.qPhiI.evalPt si
  let phiJ := p.qPhiJ.evalPt sj
  let psiI := Iv48.mul p.wi (Iv48.sub bi p.alpha)
  let psiJ := Iv48.mul p.wj (Iv48.sub bj p.alpha)
  Iv48.add (Iv48.add (Iv48.add (Iv48.sub ang area) edge) (Iv48.sub phiI phiJ)) (Iv48.add psiI psiJ)

def evalGrad3_48 (p : BoundaryIv48) (bi bj : SBetaIv48)
    (sd cd dxi dxj dyi dyj r2 rIv : Iv48) : Option (Iv48 × Iv48 × Iv48) :=
  match Iv48.inv r2, Iv48.inv rIv with
  | some invR2, some invR =>
    let detaDsi := Iv48.inter (Iv48.mul (Iv48.neg dyi) invR2) ⟨-invR.hi, 0⟩
    let detaDsj := Iv48.inter (Iv48.mul dyj invR2) ⟨0, invR.hi⟩
    let sjOverR := Iv48.mul bj.s invR
    let detaDd := Iv48.inter (Iv48.mul (Iv48.neg (Iv48.mul bj.s dxj)) invR2)
      ⟨-sjOverR.hi, sjOverR.hi⟩
    let dxiCl := Iv48.inter dxi ⟨-rIv.hi, rIv.hi⟩
    let dxjCl := Iv48.inter dxj ⟨-rIv.hi, rIv.hi⟩
    let xiOverR := Iv48.inter (Iv48.mul dxi invR) ⟨-S48, S48⟩
    let xjOverR := Iv48.inter (Iv48.mul dxj invR) ⟨-S48, S48⟩
    let gSi := Iv48.sub
      (Iv48.add
        (Iv48.add (Iv48.add (Iv48.neg (Iv48.half (Iv48.mul bj.s sd))) p.p1i)
          (Iv48.mul (Iv48.scale2 p.p2i) bi.s))
        (Iv48.mul p.dpJI detaDsi))
      (Iv48.half (Iv48.add (Iv48.mul p.lx dxiCl) (Iv48.mul p.le xiOverR)))
    let gSj := Iv48.sub
      (Iv48.add
        (Iv48.sub (Iv48.sub (Iv48.neg (Iv48.half (Iv48.mul bi.s sd))) p.p1j)
          (Iv48.mul (Iv48.scale2 p.p2j) bj.s))
        (Iv48.mul p.dpJI detaDsj))
      (Iv48.half (Iv48.add (Iv48.mul p.lx dxjCl) (Iv48.mul p.le xjOverR)))
    let sisj := Iv48.mul bi.s bj.s
    let gD := Iv48.sub
      (Iv48.add (Iv48.sub (Iv48.add p.L p.pj) (Iv48.half (Iv48.mul sisj cd)))
        (Iv48.mul p.dpJI detaDd))
      (Iv48.mul (Iv48.half (Iv48.add p.lx (Iv48.mul p.le invR))) (Iv48.mul sisj sd))
    let gXi := Iv48.add (Iv48.mul gSi bi.dsdx) (Iv48.mul p.wi bi.dbdx)
    let gXj := Iv48.add (Iv48.mul gSj bj.dsdx) (Iv48.mul p.wj bj.dbdx)
    if gXi.isValid && gXj.isValid && gD.isValid then some (gXi, gXj, gD) else none
  | _, _ => none

def evalBoundaryAnchorPts48 (p : BoundaryIv48) (branch : Nat) (pti ptj : SBetaPt48) (dIv : Iv48) :
    Option (Iv48 × Iv48) :=
  let sd := Iv48.sin dIv
  let sd2 := Iv48.sin (Iv48.half dIv)
  let sd2sq := Iv48.sq sd2
  let ds := Iv48.sub pti.s ptj.s
  let r2 := Iv48.clampNonneg (Iv48.add (Iv48.sq ds) (Iv48.scale4 (Iv48.mul (Iv48.mul pti.s ptj.s) sd2sq)))
  match Iv48.sqrt (Iv48.quarter r2) with
  | none => none
  | some ell =>
    let dxi := Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s sd2sq))
    let dxj := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul pti.s sd2sq))
    let dyi := Iv48.mul ptj.s sd
    let dyj := Iv48.mul pti.s sd
    let etaOpt : Option (Nat × Iv48) :=
      if branch == 1 && (0 : Int64) < dxi.lo then (Iv48.div dyi dxi).map (fun q => (1, Iv48.clamp (Iv48.atan q) 0 piHi48))
      else if branch == 2 && (0 : Int64) < dxj.lo then (Iv48.div dyj dxj).map (fun q => (2, Iv48.clamp (Iv48.atan q) 0 piHi48))
      else if branch == 3 && (0 : Int64) < dyi.lo then (Iv48.div dxi dyi).map (fun q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 piHi48))
      else none
    match etaOpt with
    | none => none
    | some (br, etaAng) =>
      let v := evalBoundaryObjPt48 p pti.s ptj.s pti.beta ptj.beta dIv sd ell br etaAng
      if v.isValid && r2.isValid then some (v, r2) else none

def evalBoundaryAnchor48 (p : BoundaryIv48) (branch : Nat) (ax ay : Int64) (dIv : Iv48) :
    Option (Iv48 × Iv48) :=
  match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
  | some pti, some ptj => evalBoundaryAnchorPts48 p branch pti ptj dIv
  | _, _ => none

def diagEtaClamp48 (p : BoundaryIv48) (bx by_ : Iv48) (sLo zHi : Int64) : Option Iv48 :=
  if !(p.enforceLo && (0 : Int64) < zHi && zHi < piLo48 && (0 : Int64) < sLo) then none
  else
    match evalSBetaIv48 p (Iv48.hull bx by_) with
    | none => none
    | some bh =>
      if !((0 : Int64) < bh.dbdx.lo) then none
      else
        let sc := Iv48.sincLo zHi
        if sc ≤ (0 : Int64) then none
        else
          let den1 := Iv48.mul (Iv48.mul bh.dbdx ⟨sLo, sLo⟩) ⟨sc, sc⟩
          let (sh, ch) := Iv48.sinCosPt (cdivPos64 zHi 2)
          if !((0 : Int64) < ch.lo) then none
          else
            match Iv48.div ⟨bh.dsdx.hi, bh.dsdx.hi⟩ den1, Iv48.div sh ch with
            | some k1, some k2 =>
              let kSum := Iv48.add k1 k2
              if !kSum.isValid then none
              else
                let atK := Iv48.atanPt kSum.hi
                let lo := max (0 : Int64) (halfPiLo48 - atK.hi)
                let hi := min piHi48 (halfPiHi48 + atK.hi)
                some ⟨lo, hi⟩
            | _, _ => none

def computeDLenBounds48 (p : BoundaryIv48) (bi bj : SBetaIv48) :
    Option (Int64 × Int64 × Bool) :=
  let dsMin : Int64 := max (0 : Int64) (max (bi.s.lo - bj.s.hi) (bj.s.lo - bi.s.hi))
  let remHi := p.lMaxSq.hi - (Iv48.sq ⟨dsMin, dsMin⟩).lo
  if remHi < (0 : Int64) then none
  else
    let twoSiSj := Iv48.scale2 (Iv48.mul bi.s bj.s)
    let numCos := Iv48.sub (Iv48.add (Iv48.sq bi.s) (Iv48.sq bj.s)) p.lMaxSq
    match Iv48.div numCos twoSiSj with
    | none => some (0, piHi48, false)
    | some cIv =>
      if S48 < cIv.lo then none
      else if cIv.hi ≤ -S48 then some (piHi48, piHi48, false)
      else
        match Iv48.acos (Iv48.clampUnit cIv) with
        | none => some (0, piHi48, false)
        | some dLenIv => some (dLenIv.lo, dLenIv.hi, -S48 < cIv.lo && cIv.hi < S48)

@[inline] def widestAxis3 (b : Box3_48) : Nat :=
  let wx := b.x.hi - b.x.lo
  let wy := b.y.hi - b.y.lo
  let wz := b.z.hi - b.z.lo
  if wx ≥ wy && wx ≥ wz then 0 else if wy ≥ wz then 1 else 2

/-- Helper: re-evaluate 3D gradient on a thin surface `zSurf`, checking `branch` positivity and returning `none` on failure. -/
def evalThinSurfGrad48 (p : BoundaryIv48) (branch : Nat) (bi bj : SBetaIv48) (ds : Iv48) (zSurf : Iv48) :
    Option (Iv48 × Iv48 × Iv48 × Iv48 × Iv48) :=
  if !((0 : Int64) ≤ zSurf.lo && zSurf.hi ≤ piLo48) then none
  else
    let (sdS, cdS) := Iv48.sinCosIv zSurf
    let sd2S := Iv48.sin (Iv48.half zSurf)
    let sd2sqS := Iv48.sq sd2S
    let r2S := Iv48.add (Iv48.sq ds) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) sd2sqS))
    if r2S.isValid && (0 : Int64) < r2S.lo then
      match Iv48.sqrt r2S with
      | none => none
      | some rIvS =>
        let dxiS := Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s sd2sqS))
        let dxjS := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s sd2sqS))
        let dyiS := Iv48.mul bj.s sdS
        let dyjS := Iv48.mul bi.s sdS
        let brOk :=
          if branch == 1 then (0 : Int64) < dxiS.lo
          else if branch == 2 then (0 : Int64) < dxjS.lo
          else if branch == 3 then (0 : Int64) < dyiS.lo
          else false
        if !brOk then none
        else
          match evalGrad3_48 p bi bj sdS cdS dxiS dxjS dyiS dyjS r2S rIvS with
          | some (gxiS, gxjS, gdS) => some (gxiS, gxjS, gdS, sdS, r2S)
          | none => none
    else none

/-- Reuse `(gxi, gxj, gd, sd, r2)` only when `zSurf ⊆ zIv`; otherwise require verified `evalThinSurfGrad48`. -/
@[inline] def resolveSurfGrad48 (p : BoundaryIv48) (branch : Nat) (bi bj : SBetaIv48)
    (ds zIv zSurf gxi gxj gd sd r2 : Iv48) (force : Bool := false) :
    Option (Iv48 × Iv48 × Iv48 × Iv48 × Iv48) :=
  if zIv.lo ≤ zSurf.lo && zSurf.hi ≤ zIv.hi then
    if force || zSurf.hi - zSurf.lo < fdivPos64 (zIv.hi - zIv.lo) 2 then
      match evalThinSurfGrad48 p branch bi bj ds zSurf with
      | some r => some r
      | none => some (gxi, gxj, gd, sd, r2)
    else some (gxi, gxj, gd, sd, r2)
  else evalThinSurfGrad48 p branch bi bj ds zSurf

def boundaryStepBox48 (p : BoundaryIv48) (bound48 : Int64) (b : Box3_48) : StepRes Box3_48 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then .ok
  else if b.z.hi < (0 : Int64) || p.dMax.hi < b.x.lo || p.dMax.hi < b.y.lo then .ok
  else
    -- Clamp evaluation strictly to `[0, dMax.hi]` so `0`-slack corners at `D_max` never overshoot.
    let bx : Iv48 := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
    let by_ : Iv48 := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
    match evalSBetaIv48 p bx, evalSBetaIv48 p by_ with
    | none, _ | _, none => .split (widestAxis3 b) b
    | some bi, some bj =>
      let dAngLo := bi.beta.lo + p.cutTermLo + bj.beta.lo
      let dAngHi := min piHi48 (bi.beta.hi + p.cutTermHi + bj.beta.hi)
      let dLoAng := if p.enforceLo then
        max (0 : Int64) (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi))
      else (0 : Int64)
      let dLoHi := if p.enforceLo then
        max (0 : Int64) (max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo))
      else (0 : Int64)
      let zLo0 := max b.z.lo dLoAng
      let zHi0 := min b.z.hi dAngHi
      if zHi0 < zLo0 then .ok
      else
        -- `sin(z/2) ≤ z/2`: O(1) upper bound without calling `sinCosPt`.
        let sd2HiVal : Int64 := min S48 (cdivPos64 zHi0 2)
        let dsMax : Int64 := max (absU64 (bi.s.hi - bj.s.lo)).toInt64 (absU64 (bj.s.hi - bi.s.lo)).toInt64
        let r2Est := Iv48.add (Iv48.sq ⟨dsMax, dsMax⟩)
          (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq ⟨sd2HiVal, sd2HiVal⟩)))
        let dLenRes : Option (Int64 × Int64 × Bool) :=
          if r2Est.isValid && r2Est.hi ≤ p.lMaxSq.lo then some (piHi48, piHi48, false)
          else computeDLenBounds48 p bi bj
        match dLenRes with
        | none => .ok
        | some (dLenLo, dLenHi, dLenSmooth) =>
          let zHi := min zHi0 dLenHi
          if zHi < zLo0 then .ok
          else
            let zIv : Iv48 := ⟨zLo0, zHi⟩
            -- Keep `b.x`/`b.y` grid-aligned for splitting unless clamped; pass `bx, by_` to evaluation.
            let b' : Box3_48 := ⟨b.x, b.y, zIv⟩
            let (sd, cd) := Iv48.sinCosIv zIv
            let sd2 := Iv48.sin (Iv48.half zIv)
            let sd2sq := Iv48.sq sd2
            let ds := Iv48.sub bi.s bj.s
            let r2 := Iv48.add (Iv48.sq ds) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) sd2sq))
            if !r2.isValid then .split (widestAxis3 b') b'
            else if p.lMaxSq.hi < r2.lo then .ok
            else
              let r2cl := Iv48.clamp r2 0 p.lMaxSq.hi
              match Iv48.sqrt (Iv48.quarter r2cl) with
              | none => .split (widestAxis3 b') b'
              | some ell =>
                let dxi := Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s sd2sq))
                let dxj := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s sd2sq))
                let dyi := Iv48.mul bj.s sd
                let dyj := Iv48.mul bi.s sd
                let (branch, etaAng0) := evalEtaBranch48 dxi dxj dyi dyj r2
                let etaAng :=
                  if branch == 0 then
                    match diagEtaClamp48 p bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                    | some cl => cl
                    | none => etaAng0
                  else etaAng0
                if boundaryNatOk48 p bound48 bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng ||
                   dMaxCornerDomOk48 p bx by_ bi bj zIv r2cl ell then .ok
                else if branch != 0 && (0 : Int64) ≤ zIv.lo && zIv.hi ≤ piLo48 then
                    -- Reuse `rIv = 2 * ell` whenever `r2` was not clamped (saves 1 full 128-bit `sqrt` per box!)
                    let rIvOpt := if r2.hi ≤ p.lMaxSq.hi then some (Iv48.scale2 ell) else Iv48.sqrt r2
                    match rIvOpt with
                    | none => .split (widestAxis3 b') b'
                    | some rIv =>
                      match evalGrad3_48 p bi bj sd cd dxi dxj dyi dyj r2 rIv with
                      | none => .split (widestAxis3 b') b'
                      | some (gxi, gxj, gd) =>
                        -- Unconditional monotone `z` domain-trimming (4-line Lean proof!):
                        -- `gd ≥ 0` => raise `z.lo` to `min(zHi, dAngLo, dLenLo)`
                        -- `gd ≤ 0` => lower `z.hi` to `max(zLo0, dLoHi)`
                        let zTrim : Iv48 :=
                          if (0 : Int64) ≤ gd.lo then
                            ⟨max zLo0 (min zHi (min dAngLo dLenLo)), zHi⟩
                          else if gd.hi ≤ (0 : Int64) then
                            ⟨zLo0, min zHi (max zLo0 dLoHi)⟩
                          else zIv
                        let bTrim : Box3_48 := ⟨b.x, b.y, zTrim⟩
                        let defAx2 := if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1
                        -- Case 0: Flat Upper / Lower Face Collapse (`zTrim` is a 0-width point!)
                        if zTrim.lo == zTrim.hi then
                          let zFlat := zTrim.lo
                          match resolveSurfGrad48 p branch bi bj ds zIv zTrim gxi gxj gd sd r2 (zIv.lo < zIv.hi) with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, _, _, _) =>
                          if !(gxiS.isValid && gxjS.isValid) then .split defAx2 bTrim
                          else
                            let ax := Iv48.mvtAnchor bx gxiS
                            let ay := Iv48.mvtAnchor by_ gxjS
                            let rx := Iv48.mvtRem bx gxiS ax
                            let ry := Iv48.mvtRem by_ gxjS ay
                            let splitAx := if le128U (Iv48.splitScore by_ gxjS) (Iv48.splitScore bx gxiS) then 0 else 1
                            match evalBoundaryAnchor48 p branch ax ay zTrim with
                            | some (va, r2a) =>
                              if rx != OVERFLOW48 && ry != OVERFLOW48 && va.hi + rx + ry ≤ bound48 then .ok
                              else
                                let refuted :=
                                  if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                     (0 : Int64) ≤ zFlat && zFlat ≤ piLo48 && r2a.hi ≤ p.lMaxSq.lo &&
                                     bound48 + (2 : Int64) < va.lo then
                                    match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                    | some pti, some ptj =>
                                      let dHiF := pti.beta.lo + p.cutTermLo + ptj.beta.lo
                                      let dLoF := if p.enforceLo then
                                        max (0 : Int64) (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
                                      else (0 : Int64)
                                      dLoF ≤ zFlat && zFlat ≤ dHiF
                                    | _, _ => false
                                  else false
                                if refuted then .refute else .split splitAx bTrim
                            | none => .split splitAx bTrim
                        -- Case 1: Unrestricted 2D Upper Angle-Surface Collapse (`δ = β_i + cutMult α + β_j`)
                        -- Union lemma: `dAngLo ≤ zHi` => `[zLo0, dAngHi] ⊆ zIv ∪ zSurf`, so
                        -- `gd.lo ≥ 0` on `zIv` AND `gdS.lo ≥ 0` on `zSurf` proves `F(x,y,δ) ≤ F(x,y,d_ang)`.
                        else if (0 : Int64) ≤ gd.lo && dAngLo ≤ zHi && dAngHi ≤ piLo48 &&
                                (dAngHi ≤ dLenLo || dAngHi ≤ zHi) then
                          let zSurf : Iv48 := ⟨dAngLo, dAngHi⟩
                          match resolveSurfGrad48 p branch bi bj ds zIv zSurf gxi gxj gd sd r2 with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, gdS, _, r2S) =>
                          if !((0 : Int64) ≤ gdS.lo) then .split defAx2 bTrim
                          else
                            let bNext : Box3_48 :=
                              if r2S.isValid && r2S.hi ≤ p.lMaxSq.lo then ⟨b.x, b.y, zSurf⟩ else bTrim
                            let tgx := Iv48.add gxiS (Iv48.mul gdS bi.dbdx)
                            let tgy := Iv48.add gxjS (Iv48.mul gdS bj.dbdx)
                            if !(tgx.isValid && tgy.isValid) then .split defAx2 bNext
                            else
                              let ax := Iv48.mvtAnchor bx tgx
                              let ay := Iv48.mvtAnchor by_ tgy
                              let rx := Iv48.mvtRem bx tgx ax
                              let ry := Iv48.mvtRem by_ tgy ay
                              let splitAx := if le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1
                              -- 0-slack exact `(D_max, D_max, 2α)` corner check (0-ULP 128-bit closed form!)
                              if p.corner2AlphaOk && ax == p.dMax.hi && ay == p.dMax.hi &&
                                 rx == (0 : Int64) && ry == (0 : Int64) then .ok
                              else
                                match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                | some pti, some ptj =>
                                  let dzA : Iv48 := ⟨pti.beta.lo + p.cutTermLo + ptj.beta.lo,
                                                     min piLo48 (pti.beta.hi + p.cutTermHi + ptj.beta.hi)⟩
                                  match evalBoundaryAnchorPts48 p branch pti ptj dzA with
                                  | some (va, r2a) =>
                                    if rx != OVERFLOW48 && ry != OVERFLOW48 && va.hi + rx + ry ≤ bound48 then .ok
                                    else if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                            r2a.hi ≤ p.lMaxSq.lo && dzA.hi ≤ piLo48 && bound48 + (2 : Int64) < va.lo then .refute
                                    else .split splitAx bNext
                                  | none => .split splitAx bNext
                                | _, _ => .split splitAx bNext
                        -- Case 2: Unrestricted 2D Upper Chord-Length-Surface Collapse (`r² = lMaxSq`)
                        -- Union lemma: `dLenLo ≤ zHi` => `[zLo0, dLenHi] ⊆ zIv ∪ zSurf`, so
                        -- `gd.lo ≥ 0` on `zIv` AND `gdS.lo ≥ 0` on `zSurf` proves `F(x,y,δ) ≤ F(x,y,d_len)`.
                        else if (0 : Int64) ≤ gd.lo && dLenSmooth && dLenLo ≤ zHi &&
                                (dLenHi ≤ dAngLo || dLenHi ≤ zHi) then
                          let zSurf : Iv48 := ⟨dLenLo, dLenHi⟩
                          match resolveSurfGrad48 p branch bi bj ds zIv zSurf gxi gxj gd sd r2 with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, gdS, sdS, _) =>
                          if !((0 : Int64) ≤ gdS.lo && (0 : Int64) < sdS.lo) then .split defAx2 bTrim
                          else
                            let bNext : Box3_48 := if dLenHi ≤ dAngLo then ⟨b.x, b.y, zSurf⟩ else bTrim
                            let si2 := Iv48.sq bi.s
                            let sj2 := Iv48.sq bj.s
                            let denI := Iv48.scale2 (Iv48.mul (Iv48.mul si2 bj.s) sdS)
                            let denJ := Iv48.scale2 (Iv48.mul (Iv48.mul sj2 bi.s) sdS)
                            let numI := Iv48.neg (Iv48.add (Iv48.sub si2 sj2) p.lMaxSq)
                            let numJ := Iv48.neg (Iv48.add (Iv48.sub sj2 si2) p.lMaxSq)
                            match Iv48.div numI denI, Iv48.div numJ denJ with
                            | some ddi, some ddj =>
                              let tgx := Iv48.add gxiS (Iv48.mul (Iv48.mul gdS ddi) bi.dsdx)
                              let tgy := Iv48.add gxjS (Iv48.mul (Iv48.mul gdS ddj) bj.dsdx)
                              if !(tgx.isValid && tgy.isValid) then .split defAx2 bNext
                              else
                                let ax := Iv48.mvtAnchor bx tgx
                                let ay := Iv48.mvtAnchor by_ tgy
                                let rx := Iv48.mvtRem bx tgx ax
                                let ry := Iv48.mvtRem by_ tgy ay
                                let splitAx := if le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1
                                match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                | some pti, some ptj =>
                                  let cNum := Iv48.sub (Iv48.add (Iv48.sq pti.s) (Iv48.sq ptj.s)) p.lMaxSq
                                  let cDen := Iv48.scale2 (Iv48.mul pti.s ptj.s)
                                  match Iv48.div cNum cDen with
                                  | some cA =>
                                    match Iv48.acos (Iv48.clampUnit cA) with
                                    | some dzA =>
                                      match evalBoundaryAnchorPts48 p branch pti ptj dzA with
                                      | some (va, _) =>
                                        if rx != OVERFLOW48 && ry != OVERFLOW48 && va.hi + rx + ry ≤ bound48 then .ok
                                        else if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                                cA.hi < S48 && -S48 < cA.lo &&
                                                dzA.hi ≤ pti.beta.lo + p.cutTermLo + ptj.beta.lo &&
                                                (!p.enforceLo || max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo) ≤ dzA.lo) &&
                                                bound48 + (2 : Int64) < va.lo then .refute
                                        else .split splitAx bNext
                                      | none => .split splitAx bNext
                                    | none => .split splitAx bNext
                                  | none => .split splitAx bNext
                                | _, _ => .split splitAx bNext
                            | _, _ => .split defAx2 bNext
                        -- Case 3: Unrestricted 2D Lower Angle-Surface Collapse (`δ = |β_i - β_j|`)
                        -- Union lemma: `zLo0 ≤ dLoHi` => `[dLoAng, zHi] ⊆ zSurf ∪ zIv`.
                        else if p.enforceLo && gd.hi ≤ (0 : Int64) &&
                                ((by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo)) ||
                                 (bx.hi ≤ by_.lo && (by_.hi ≤ p.dMax.lo || bi.beta.hi ≤ bj.beta.lo))) &&
                                zLo0 ≤ dLoHi then
                          let zSurf : Iv48 := ⟨dLoAng, dLoHi⟩
                          match resolveSurfGrad48 p branch bi bj ds zIv zSurf gxi gxj gd sd r2 with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, gdS, _, _) =>
                          if !(gdS.hi ≤ (0 : Int64)) then .split defAx2 bTrim
                          else
                            let bNext : Box3_48 := ⟨b.x, b.y, zSurf⟩
                            let sgn : Int64 := if by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo) then (1 : Int64) else (-1 : Int64)
                            let tgx := Iv48.add gxiS (Iv48.scaleInt sgn (Iv48.mul gdS bi.dbdx))
                            let tgy := Iv48.add gxjS (Iv48.scaleInt (-sgn) (Iv48.mul gdS bj.dbdx))
                            if !(tgx.isValid && tgy.isValid) then .split defAx2 bNext
                            else
                              let ax := Iv48.mvtAnchor bx tgx
                              let ay := Iv48.mvtAnchor by_ tgy
                              let rx := Iv48.mvtRem bx tgx ax
                              let ry := Iv48.mvtRem by_ tgy ay
                              let splitAx := if le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1
                              match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                              | some pti, some ptj =>
                                let dzA := Iv48.clampNonneg
                                  (if (0 : Int64) < sgn then Iv48.sub pti.beta ptj.beta else Iv48.sub ptj.beta pti.beta)
                                match evalBoundaryAnchorPts48 p branch pti ptj dzA with
                                | some (va, r2a) =>
                                  if rx != OVERFLOW48 && ry != OVERFLOW48 && va.hi + rx + ry ≤ bound48 then .ok
                                  else if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                          r2a.hi ≤ p.lMaxSq.lo && bound48 + (2 : Int64) < va.lo then .refute
                                  else .split splitAx bNext
                                | none => .split splitAx bNext
                              | _, _ => .split splitAx bNext
                        -- Case 4: General 3D Signed-MVT with aspect-ratio-safe split on `bTrim`
                        else
                          let ax := Iv48.mvtAnchor bx gxi
                          let ay := Iv48.mvtAnchor by_ gxj
                          let az := Iv48.mvtAnchor zTrim gd
                          let rx := Iv48.mvtRem bx gxi ax
                          let ry := Iv48.mvtRem by_ gxj ay
                          let rz := Iv48.mvtRem zTrim gd az
                          let scX := Iv48.splitScore bx gxi
                          let scY := Iv48.splitScore by_ gxj
                          let scZ := Iv48.splitScore zTrim gd
                          let splitAx :=
                            if le128U scY scX && le128U scZ scX then 0
                            else if le128U scZ scY then 1 else 2
                          match evalBoundaryAnchor48 p branch ax ay ⟨az, az⟩ with
                          | some (va, r2a) =>
                            if rx != OVERFLOW48 && ry != OVERFLOW48 && rz != OVERFLOW48 &&
                               Iv48.sum4Le48 va.hi rx ry rz bound48 then .ok
                            else
                              let refuted :=
                                if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                   (0 : Int64) ≤ az && az ≤ piLo48 && r2a.hi ≤ p.lMaxSq.lo &&
                                   bound48 + (2 : Int64) < va.lo then
                                  match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                  | some pti, some ptj =>
                                    let dHiF := pti.beta.lo + p.cutTermLo + ptj.beta.lo
                                    let dLoF := if p.enforceLo then
                                      max (0 : Int64) (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
                                    else (0 : Int64)
                                    dLoF ≤ az && az ≤ dHiF
                                  | _, _ => false
                                else false
                              if refuted then .refute else .split splitAx bTrim
                          | none => .split splitAx bTrim
                  else
                    .split (widestAxis3 b') b'

def worklist3_48 (step : Box3_48 → StepRes Box3_48) : Nat → List (Nat × Box3_48) → UInt8
  | _, [] => 0
  | 0, _ => 2
  | fuel + 1, (d, b) :: rest =>
    match step b with
    | .ok => worklist3_48 step fuel rest
    | .refute => 1
    | .split ax b' =>
      if d == 0 then 2
      else
        let wx := b'.x.hi - b'.x.lo
        let wy := b'.y.hi - b'.y.lo
        let wz := b'.z.hi - b'.z.lo
        if wx ≤ (1 : Int64) && wy ≤ (1 : Int64) && wz ≤ (1 : Int64) then 2
        else
          let chosen :=
            if ax == 0 && wx > (1 : Int64) then 0
            else if ax == 1 && wy > (1 : Int64) then 1
            else if ax == 2 && wz > (1 : Int64) then 2
            else if wx ≥ wy && wx ≥ wz then 0
            else if wy ≥ wz then 1 else 2
          let (b1, b2) :=
            if chosen == 0 then let (x1, x2) := b'.x.split; (⟨x1, b'.y, b'.z⟩, ⟨x2, b'.y, b'.z⟩)
            else if chosen == 1 then let (y1, y2) := b'.y.split; (⟨b'.x, y1, b'.z⟩, ⟨b'.x, y2, b'.z⟩)
            else let (z1, z2) := b'.z.split; (⟨b'.x, b'.y, z1⟩, ⟨b'.x, b'.y, z2⟩)
          worklist3_48 step fuel ((d - 1, b1) :: (d - 1, b2) :: rest)

/-! #### Fast `Iv48` Virtual Leaf Pad Triangle Oracle (`T_pad`) -/

structure PadIv48 where
  cConst : Iv48
  cConst2 : Iv48
  cTheta : Iv48
  cTheta2 : Iv48
  cThetaA : Iv48
  cThetaD : Iv48
  lxAD : Iv48
  leAD : Iv48
  lxD : Iv48
  leD : Iv48
  lxA : Iv48
  leA : Iv48
  qAD : QuadCoeff48
  qD : QuadCoeff48
  qA : QuadCoeff48
  areaSgn : Int64
  valid : Bool

def toPadIv48 (p : PadIv) : PadIv48 :=
  let cConst := Iv48.ofFixedIv p.cConst
  let cConst2 := Iv48.ofFixedIv p.cConst2
  let cTheta := Iv48.ofFixedIv p.cTheta
  let cTheta2 := Iv48.ofFixedIv p.cTheta2
  let cThetaA := Iv48.ofFixedIv p.cThetaA
  let cThetaD := Iv48.ofFixedIv p.cThetaD
  let lxAD := Iv48.ofFixedIv p.lxAD
  let leAD := Iv48.ofFixedIv p.leAD
  let lxD := Iv48.ofFixedIv p.lxD
  let leD := Iv48.ofFixedIv p.leD
  let lxA := Iv48.ofFixedIv p.lxA
  let leA := Iv48.ofFixedIv p.leA
  let ok := cConst.isValid && cConst2.isValid && cTheta.isValid && cTheta2.isValid &&
            cThetaA.isValid && cThetaD.isValid && lxAD.isValid && leAD.isValid &&
            lxD.isValid && leD.isValid && lxA.isValid && leA.isValid
  { cConst, cConst2, cTheta, cTheta2, cThetaA, cThetaD, lxAD, leAD, lxD, leD, lxA, leA
    qAD := mkQuadCoeff48 lxAD leAD, qD := mkQuadCoeff48 lxD leD, qA := mkQuadCoeff48 lxA leA
    areaSgn := Int64.ofInt p.areaSgn, valid := ok }

def evalPadObj48 (p : PadIv48) (uIv vIv thIv wIv : Iv48) (branch : Nat) (thAng : Iv48) : Iv48 :=
  let scIv := Iv48.sincIv thIv
  let areaCoeff := Iv48.scaleInt p.areaSgn (Iv48.mul (Iv48.mul uIv vIv) scIv)
  let angPlusArea :=
    if branch == 2 then
      Iv48.add (Iv48.add p.cConst2 (Iv48.mul (Iv48.add p.cTheta2 areaCoeff) thIv)) (Iv48.mul p.cThetaD thAng)
    else
      Iv48.add (Iv48.add p.cConst (Iv48.mul (Iv48.add p.cTheta areaCoeff) thIv)) (Iv48.mul p.cThetaA thAng)
  let eAD := p.qAD.eval wIv
  let eD := p.qD.eval vIv
  let eA := p.qA.eval uIv
  Iv48.add angPlusArea (Iv48.add (Iv48.add eAD eD) eA)

def evalPadObjPt48 (p : PadIv48) (uIv vIv thIv st wIv : Iv48) (branch : Nat) (thAng : Iv48) : Iv48 :=
  let area := Iv48.scaleInt p.areaSgn (Iv48.mul (Iv48.mul uIv vIv) st)
  let ang :=
    if branch == 2 then
      Iv48.add (Iv48.add p.cConst2 (Iv48.mul p.cTheta2 thIv)) (Iv48.mul p.cThetaD thAng)
    else
      Iv48.add (Iv48.add p.cConst (Iv48.mul p.cTheta thIv)) (Iv48.mul p.cThetaA thAng)
  let eAD := p.qAD.evalPt wIv
  let eD := p.qD.evalPt vIv
  let eA := p.qA.evalPt uIv
  Iv48.add (Iv48.add area ang) (Iv48.add (Iv48.add eAD eD) eA)

def evalPadGrad3_48 (p : PadIv48) (uIv vIv st ct dxA dxD dyA dyD w2Iv wIv : Iv48) :
    Option (Iv48 × Iv48 × Iv48) :=
  match Iv48.inv w2Iv, Iv48.inv wIv with
  | some invW2, some invW =>
    let dthADu := Iv48.inter (Iv48.mul (Iv48.neg dyA) invW2) ⟨-invW.hi, 0⟩
    let dthADv := Iv48.inter (Iv48.mul dyD invW2) ⟨0, invW.hi⟩
    let vOverW := Iv48.mul vIv invW
    let dthADt := Iv48.inter (Iv48.mul (Iv48.neg (Iv48.mul vIv dxD)) invW2) ⟨-vOverW.hi, vOverW.hi⟩
    let dxACl := Iv48.inter dxA ⟨-wIv.hi, wIv.hi⟩
    let dxDCl := Iv48.inter dxD ⟨-wIv.hi, wIv.hi⟩
    let xAOverW := Iv48.inter (Iv48.mul dxA invW) ⟨-S48, S48⟩
    let xDOverW := Iv48.inter (Iv48.mul dxD invW) ⟨-S48, S48⟩
    let gu := Iv48.add
      (Iv48.add (Iv48.add (Iv48.scaleInt p.areaSgn (Iv48.mul vIv st)) (Iv48.mul p.cThetaA dthADu))
        (Iv48.add (Iv48.mul (Iv48.scale2 p.lxAD) dxACl) (Iv48.mul p.leAD xAOverW)))
      (Iv48.add (Iv48.mul (Iv48.scale2 p.lxA) uIv) p.leA)
    let gv := Iv48.add
      (Iv48.add (Iv48.add (Iv48.scaleInt p.areaSgn (Iv48.mul uIv st)) (Iv48.mul p.cThetaA dthADv))
        (Iv48.add (Iv48.mul (Iv48.scale2 p.lxAD) dxDCl) (Iv48.mul p.leAD xDOverW)))
      (Iv48.add (Iv48.mul (Iv48.scale2 p.lxD) vIv) p.leD)
    let uv := Iv48.mul uIv vIv
    let coeffW := Iv48.add (Iv48.scale2 p.lxAD) (Iv48.mul p.leAD invW)
    let gt := Iv48.add
      (Iv48.add (Iv48.add (Iv48.scaleInt p.areaSgn (Iv48.mul uv ct)) p.cTheta) (Iv48.mul p.cThetaA dthADt))
      (Iv48.mul coeffW (Iv48.mul uv st))
    if gu.isValid && gv.isValid && gt.isValid then some (gu, gv, gt) else none
  | _, _ => none

def evalPadAnchor48 (p : PadIv48) (branch : Nat) (au av at_ : Int64) : Option Iv48 :=
  let uIv : Iv48 := ⟨au, au⟩
  let vIv : Iv48 := ⟨av, av⟩
  let thIv : Iv48 := ⟨at_, at_⟩
  let st := (Iv48.sinCosPt at_).1
  let st2 := Iv48.sin (Iv48.half thIv)
  let st2sq := Iv48.sq st2
  let du := Iv48.sub uIv vIv
  let w2 := Iv48.clampNonneg (Iv48.add (Iv48.sq du) (Iv48.scale4 (Iv48.mul (Iv48.mul uIv vIv) st2sq)))
  match Iv48.sqrt w2 with
  | none => none
  | some wIv =>
    let dxA := Iv48.add du (Iv48.scale2 (Iv48.mul vIv st2sq))
    let dxD := Iv48.add (Iv48.neg du) (Iv48.scale2 (Iv48.mul uIv st2sq))
    let dyA := Iv48.mul vIv st
    let dyD := Iv48.mul uIv st
    let thOpt : Option (Nat × Iv48) :=
      if branch == 1 && (0 : Int64) < dxA.lo then (Iv48.div dyA dxA).map (fun q => (1, Iv48.clamp (Iv48.atan q) 0 piHi48))
      else if branch == 2 && (0 : Int64) < dxD.lo then (Iv48.div dyD dxD).map (fun q => (2, Iv48.clamp (Iv48.atan q) 0 piHi48))
      else if branch == 3 && (0 : Int64) < dyA.lo then (Iv48.div dxA dyA).map (fun q => (3, Iv48.clamp (Iv48.sub Iv48.halfPi (Iv48.atan q)) 0 piHi48))
      else none
    match thOpt with
    | none => none
    | some (br, thAng) =>
      let v := evalPadObjPt48 p uIv vIv thIv st wIv br thAng
      if v.isValid then some v else none

def padStepBox48 (p : PadIv48) (bound48 : Int64) (b : Box3_48) : StepRes Box3_48 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then .ok
  else if b.x.hi < (0 : Int64) || S48 < b.x.lo || b.y.hi < (0 : Int64) || S48 < b.y.lo || b.z.hi < (0 : Int64) then .ok
  else
    let (st, ct) := Iv48.sinCosIv b.z
    let st2 := Iv48.sin (Iv48.half b.z)
    let st2sq := Iv48.sq st2
    let du := Iv48.sub b.x b.y
    let w2 := Iv48.clampNonneg (Iv48.add (Iv48.sq du) (Iv48.scale4 (Iv48.mul (Iv48.mul b.x b.y) st2sq)))
    match Iv48.sqrt w2 with
    | none => .split (widestAxis3 b) b
    | some wIv =>
      let dxA := Iv48.add du (Iv48.scale2 (Iv48.mul b.y st2sq))
      let dxD := Iv48.add (Iv48.neg du) (Iv48.scale2 (Iv48.mul b.x st2sq))
      let dyA := Iv48.mul b.y st
      let dyD := Iv48.mul b.x st
      let (branch, thAng) := evalEtaBranch48 dxA dxD dyA dyD w2
      let nat := evalPadObj48 p b.x b.y b.z wIv branch thAng
      if nat.isValid && nat.hi ≤ bound48 then .ok
      else if branch != 0 && (0 : Int64) ≤ b.x.lo && (0 : Int64) ≤ b.y.lo && (0 : Int64) ≤ b.z.lo && b.z.hi ≤ piLo48 then
        match evalPadGrad3_48 p b.x b.y st ct dxA dxD dyA dyD w2 wIv with
        | none => .split (widestAxis3 b) b
        | some (gu, gv, gt) =>
          let au := Iv48.mvtAnchor b.x gu
          let av := Iv48.mvtAnchor b.y gv
          let at_ := Iv48.mvtAnchor b.z gt
          let ru := Iv48.mvtRem b.x gu au
          let rv := Iv48.mvtRem b.y gv av
          let rt := Iv48.mvtRem b.z gt at_
          let scU := Iv48.splitScore b.x gu
          let scV := Iv48.splitScore b.y gv
          let scT := Iv48.splitScore b.z gt
          let splitAx :=
            if le128U scV scU && le128U scT scU then 0
            else if le128U scT scV then 1 else 2
          match evalPadAnchor48 p branch au av at_ with
          | some va =>
            if ru != OVERFLOW48 && rv != OVERFLOW48 && rt != OVERFLOW48 &&
               Iv48.sum4Le48 va.hi ru rv rt bound48 then .ok
            else if (0 : Int64) ≤ au && au ≤ S48 && (0 : Int64) ≤ av && av ≤ S48 &&
                    (0 : Int64) ≤ at_ && at_ ≤ piLo48 && bound48 + (2 : Int64) < va.lo then .refute
            else .split splitAx b
          | none => .split splitAx b
      else
        .split (widestAxis3 b) b


/-! ### Pure-`Init` Online Monotone-Bound K2 Solvers (`Iv48` + `S = 2^64` Fallback) & Open-Addressing Memo Tables -/

structure Box1_48 where
  x : Iv48
  deriving Inhabited

/-- Step result for 1-pass monotone upper-bound branch-and-bound:
  - `ok`: `∀ x ∈ b, F(x) ≤ curBound`
  - `raise lo hi`: feasible/tight leaf raised `curBound` to at least `lo + tol` (or leaf upper `hi`); re-process/accept
  - `split ax b'`: subdivide `b'` along `ax` -/
inductive UBStepRes (β : Type) where
  | ok : UBStepRes β
  | raiseLo (lo : Int64) (b' : β) : UBStepRes β
  | raiseHi (hi : Int64) : UBStepRes β
  | split (ax : Nat) (b' : β) : UBStepRes β

@[inline] def faceBoxHi48 (p : FaceIv48) (b : Box2_48)
    (s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 : Iv48) : Option Int64 :=
  let cIv := Iv48.add p.p2Pi (Iv48.add (Iv48.mul p.dp0 b.x) (Iv48.mul p.dp1 b.y))
  let aIv := Iv48.add (Iv48.add (Iv48.add area2 (Iv48.mul p.l0 s0sq)) (Iv48.mul p.l1 s1sq)) (Iv48.mul p.l2 s2sq)
  let bIv0 := Iv48.add (Iv48.add (Iv48.mul p.m0 s0) (Iv48.mul p.m1 s1)) (Iv48.mul p.m2 s2)
  let bF2 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m2 c1_1)) s0)
    (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m2 c1_0)) s1)
  let bF1 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m1 c1_2)) s0)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m1 c1_0)) s2)
  let bF0 := Iv48.add (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m0 c1_2)) s1)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m0 c1_1)) s2)
  let bIv := Iv48.inter (Iv48.inter bIv0 bF2) (Iv48.inter bF1 bF0)
  if cIv.isValid && aIv.isValid && bIv.isValid then
    match Iv48.quadMax01Upper aIv bIv with
    | some qm => some (cIv.hi + qm)
    | none => none
  else none

def faceStepWithTrigUB48 (p : FaceIv48) (bound48 hiCap48 : Int64) (b : Box2_48)
    (s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
     c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2 : Iv48) : UBStepRes Box2_48 :=
  let cIv := Iv48.add p.p2Pi (Iv48.add (Iv48.mul p.dp0 b.x) (Iv48.mul p.dp1 b.y))
  let aIv := Iv48.add (Iv48.add (Iv48.add area2 (Iv48.mul p.l0 s0sq)) (Iv48.mul p.l1 s1sq)) (Iv48.mul p.l2 s2sq)
  let bIv0 := Iv48.add (Iv48.add (Iv48.mul p.m0 s0) (Iv48.mul p.m1 s1)) (Iv48.mul p.m2 s2)
  let bF2 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m2 c1_1)) s0)
    (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m2 c1_0)) s1)
  let bF1 := Iv48.add (Iv48.mul (Iv48.add p.m0 (Iv48.mul p.m1 c1_2)) s0)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m1 c1_0)) s2)
  let bF0 := Iv48.add (Iv48.mul (Iv48.add p.m1 (Iv48.mul p.m0 c1_2)) s1)
    (Iv48.mul (Iv48.add p.m2 (Iv48.mul p.m0 c1_1)) s2)
  let bIv := Iv48.inter (Iv48.inter bIv0 bF2) (Iv48.inter bF1 bF0)
  if !(cIv.isValid && aIv.isValid && bIv.isValid) then .split 0 b
  else
    let qm0Opt := Iv48.quadMax01Upper aIv bIv
    if qm0Opt.isNone then .split 0 b
    else
    let natHi := cIv.hi + qm0Opt.getD 0
    if natHi ≤ bound48 then .ok
    else
      let da0 := Iv48.add c2_0 (Iv48.mul p.l0 s2_0)
      let da1 := Iv48.add c2_1 (Iv48.mul p.l1 s2_1)
      let da2 := Iv48.add c2_2 (Iv48.mul p.l2 s2_2)
      let daX := Iv48.sub da0 da2
      let daY := Iv48.sub da1 da2
      let db0 := Iv48.mul p.m0 c1_0
      let db1 := Iv48.mul p.m1 c1_1
      let db2 := Iv48.mul p.m2 c1_2
      let dbX := Iv48.sub db0 db2
      let dbY := Iv48.sub db1 db2
      let atCorner0Pi := b.x.lo == (0 : Int64) && piHi48 ≤ b.y.hi && p.dp1.lo == (0 : Int64) && p.dp1.hi == (0 : Int64)
      let atCornerPi0 := piHi48 ≤ b.x.hi && b.y.lo == (0 : Int64) && p.dp0.lo == (0 : Int64) && p.dp0.hi == (0 : Int64)
      let gx1 := Iv48.add p.dp0 (Iv48.add daX dbX)
      let gy1 := Iv48.add p.dp1 (Iv48.add daY dbY)
      if !(gx1.isValid && gy1.isValid) then .split 0 b
      else
        let g101 := Iv48.add (Iv48.sub p.dp0 p.dp1) (Iv48.add (Iv48.sub da0 da1) (Iv48.sub db0 db1))
        let corner1Ok :=
          (atCorner0Pi && g101.isValid && g101.hi ≤ (0 : Int64) && (0 : Int64) ≤ gy1.lo) ||
          (atCornerPi0 && g101.isValid && (0 : Int64) ≤ g101.lo && (0 : Int64) ≤ gx1.lo)
        let ax1 := Iv48.mvtAnchor b.x gx1
        let ay1 := Iv48.mvtAnchor b.y gy1
        let rx1 := Iv48.mvtRem b.x gx1 ax1
        let ry1 := Iv48.mvtRem b.y gy1 ay1
        let atExactCorner (ax ay rx ry : Int64) : Bool :=
          rx == (0 : Int64) && ry == (0 : Int64) &&
          ((ax == (0 : Int64) && ay == (0 : Int64)) ||
           (ax == (0 : Int64) && piHi48 ≤ ay && p.dp1.lo == (0 : Int64) && p.dp1.hi == (0 : Int64)) ||
           (piHi48 ≤ ax && ay == (0 : Int64) && p.dp0.lo == (0 : Int64) && p.dp0.hi == (0 : Int64)))
        let ok1 := rx1 != OVERFLOW48 && ry1 != OVERFLOW48
        let (rho1St, rho1Lo, pt1Cache) : UInt8 × Int64 × Option (Iv48 × Iv48 × Iv48) :=
          if corner1Ok || (ok1 && atExactCorner ax1 ay1 rx1 ry1) then
            (0, 0, none)
          else
            let pt1@(ca1, aa1, ba1) := evalFacePtCAB48 p ax1 ay1
            let v1a := Iv48.add (Iv48.add ca1 aa1) ba1
            if ok1 && v1a.isValid && v1a.hi + rx1 + ry1 ≤ bound48 then (0, 0, some pt1)
            else
              let feas1 := (0 : Int64) ≤ ax1 && (0 : Int64) ≤ ay1 && ax1 + ay1 ≤ piLo48 &&
                           (!p.ordered || (ax1 ≤ ay1 && ax1 + ay1 + ay1 ≤ piLo48))
              if feas1 && v1a.isValid && bound48 + (2 : Int64) < v1a.lo then (1, v1a.lo, some pt1)
              else (2, 0, some pt1)
        if rho1St == 1 then .raiseLo rho1Lo b
        else if rho1St == 2 then
          if natHi ≤ hiCap48 then .raiseHi natHi
          else
            let ax := if le128U (Iv48.splitScore b.y gy1) (Iv48.splitScore b.x gx1) then 0 else 1
            .split ax b
        else
          let needInt := !p.noInt && aIv.lo < (0 : Int64) && (0 : Int64) < bIv.hi &&
                         (Iv48.add bIv (Iv48.scale2 aIv)).lo < (0 : Int64)
          if !needInt then .ok
          else
            let algCap := min (-aIv.lo) (cdivPos64 bIv.hi 2)
            if cIv.hi + algCap ≤ bound48 then .ok
            else
              let aFull := Iv48.add (Iv48.add (Iv48.add area2f (Iv48.mul p.l0 s0sq)) (Iv48.mul p.l1 s1sq)) (Iv48.mul p.l2 s2fsq)
              let bFull := Iv48.add (Iv48.add (Iv48.mul p.m0 s0) (Iv48.mul p.m1 s1)) (Iv48.mul p.m2 s2f)
              let rhoBox : Iv48 :=
                if aFull.isValid && bFull.isValid && aFull.hi < (0 : Int64) then
                  match Iv48.div (Iv48.neg bFull) (Iv48.scale2 aFull) with
                  | some r => Iv48.clamp r 0 S48
                  | none => Iv48.unit01
                else Iv48.unit01
              let rho2Box := Iv48.sq rhoBox
              let gxi := Iv48.add p.dp0 (Iv48.add (Iv48.mul rho2Box daX) (Iv48.mul rhoBox dbX))
              let gyi := Iv48.add p.dp1 (Iv48.add (Iv48.mul rho2Box daY) (Iv48.mul rhoBox dbY))
              if !(gxi.isValid && gyi.isValid) then .split 0 b
              else
                let gi01 := Iv48.add (Iv48.sub p.dp0 p.dp1)
                  (Iv48.add (Iv48.mul rho2Box (Iv48.sub da0 da1)) (Iv48.mul rhoBox (Iv48.sub db0 db1)))
                let cornerIOk :=
                  (atCorner0Pi && gi01.isValid && gi01.hi ≤ (0 : Int64) && (0 : Int64) ≤ gyi.lo) ||
                  (atCornerPi0 && gi01.isValid && (0 : Int64) ≤ gi01.lo && (0 : Int64) ≤ gxi.lo)
                let axi := Iv48.mvtAnchor b.x gxi
                let ayi := Iv48.mvtAnchor b.y gyi
                let rxi := Iv48.mvtRem b.x gxi axi
                let ryi := Iv48.mvtRem b.y gyi ayi
                let oki := rxi != OVERFLOW48 && ryi != OVERFLOW48
                if cornerIOk || (oki && atExactCorner axi ayi rxi ryi) then .ok
                else
                  let (cai, aai, bai) :=
                    match pt1Cache with
                    | some pt1 => if axi == ax1 && ayi == ay1 then pt1 else evalFacePtCAB48 p axi ayi
                    | none => evalFacePtCAB48 p axi ayi
                  let hiI := if oki && cai.isValid && aai.isValid && bai.isValid then
                    match Iv48.quadMax01Upper aai bai with
                    | some qm => Iv48.checkedSum4 cai.hi qm rxi ryi
                    | none => none
                  else none
                  match hiI with
                  | some h =>
                    if h ≤ bound48 then .ok
                    else
                      let feasI := (0 : Int64) ≤ axi && (0 : Int64) ≤ ayi && axi + ayi ≤ piLo48 &&
                                   (!p.ordered || (axi ≤ ayi && axi + ayi + ayi ≤ piLo48)) &&
                                   aai.hi < (0 : Int64) && (0 : Int64) ≤ bai.lo &&
                                   (Iv48.add bai (Iv48.scale2 aai)).hi ≤ (0 : Int64)
                      let raised :=
                        if feasI then
                          match Iv48.div (Iv48.sq bai) (Iv48.scale4 aai) with
                          | some qt =>
                            let vinta := Iv48.sub cai qt
                            if vinta.isValid && bound48 + (2 : Int64) < vinta.lo then some vinta.lo else none
                          | none => none
                        else none
                      match raised with
                      | some lo => .raiseLo lo b
                      | none =>
                        if h ≤ hiCap48 then .raiseHi h
                        else
                          let ax := if le128U (Iv48.splitScore b.y gyi) (Iv48.splitScore b.x gxi) then 0 else 1
                          .split ax b
                  | none =>
                    let ax := if le128U (Iv48.splitScore b.y gyi) (Iv48.splitScore b.x gxi) then 0 else 1
                    .split ax b

def faceStepBoxUB48 (p : FaceIv48) (bound48 hiCap48 : Int64) (b : Box2_48) : UBStepRes Box2_48 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo then .ok
  else
    let x0 := max (0 : Int64) b.x.lo
    let y0 := max (0 : Int64) b.y.lo
    let x1 := min b.x.hi (piHi48 - y0)
    let y1 := min b.y.hi (piHi48 - x0)
    if x1 < x0 || y1 < y0 then .ok
    else if p.ordered && (y1 < x0 || piHi48 < x0 + y0 + y0) then .ok
    else
      let (x0', x1', y0', y1') :=
        if p.ordered then
          let y0a := max y0 x0
          let x1a := min x1 (min y1 (piHi48 - y0a - y0a))
          let y1a := min y1 (cdivPos64 (piHi48 - x0) 2)
          (x0, x1a, y0a, y1a)
        else (x0, x1, y0, y1)
      if x1' < x0' || y1' < y0' then .ok
      else
        let b' : Box2_48 := ⟨⟨x0', x1'⟩, ⟨y0', y1'⟩⟩
        let t2Full := Iv48.sub Iv48.pi (Iv48.add b'.x b'.y)
        let t2In := (0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ piHi48
        let (s0Raw, c1_0, s2_0, c2_0) := Iv48.sinCosWithDoubleIv b'.x
        let (s1Raw, c1_1, s2_1, c2_1) := Iv48.sinCosWithDoubleIv b'.y
        let (s2f, c1_2, s2_2, c2_2) := Iv48.sinCosWithDoubleIv t2Full
        let s0 := Iv48.clampNonneg s0Raw
        let s1 := Iv48.clampNonneg s1Raw
        let s2 := Iv48.clampNonneg (if t2In then s2f else Iv48.sin (Iv48.clamp t2Full 0 piHi48))
        let s0sq := Iv48.sq s0
        let s1sq := Iv48.sq s1
        let s2sq := Iv48.sq s2
        let area2 := Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2)
        match faceBoxHi48 p b' s0 s1 s2 s0sq s1sq s2sq area2 c1_0 c1_1 c1_2 with
        | some h =>
          if h ≤ bound48 then .ok
          else
            let s2fsq := if t2In then s2sq else Iv48.sq s2f
            let area2f := if t2In then area2 else Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2f)
            faceStepWithTrigUB48 p bound48 hiCap48 b' s0 s1 s2 s0sq s1sq s2sq area2 s2f s2fsq area2f
              c2_0 s2_0 c1_0 c2_1 s2_1 c1_1 c2_2 s2_2 c1_2
        | none => .split 0 b'

def faceLeafHi48 (p : FaceIv48) (b : Box2_48) : Option Int64 :=
  let t2Full := Iv48.sub Iv48.pi (Iv48.add b.x b.y)
  let t2In := (0 : Int64) ≤ t2Full.lo && t2Full.hi ≤ piHi48
  let (s0Raw, c1_0, _, _) := Iv48.sinCosWithDoubleIv b.x
  let (s1Raw, c1_1, _, _) := Iv48.sinCosWithDoubleIv b.y
  let (s2f, c1_2, _, _) := Iv48.sinCosWithDoubleIv t2Full
  let s0 := Iv48.clampNonneg s0Raw
  let s1 := Iv48.clampNonneg s1Raw
  let s2 := Iv48.clampNonneg (if t2In then s2f else Iv48.sin (Iv48.clamp t2Full 0 piHi48))
  faceBoxHi48 p b s0 s1 s2 (Iv48.sq s0) (Iv48.sq s1) (Iv48.sq s2)
    (Iv48.scale2 (Iv48.mul (Iv48.mul s0 s1) s2)) c1_0 c1_1 c1_2

def worklist2UB48 (p : FaceIv48) (tol48 : Int64) :
    Nat → Int64 → Int64 → List (Nat × Box2_48) → Option (Int64 × Int64)
  | _, curBound, baseBound, [] => some (curBound, baseBound)
  | 0, _, _, _ => none
  | fuel + 1, curBound, baseBound, (d, b) :: rest =>
    let hiCap := baseBound + fdivPos64 tol48 2
    match faceStepBoxUB48 p curBound hiCap b with
    | .ok => worklist2UB48 p tol48 fuel curBound baseBound rest
    | .raiseHi h =>
      let b' := max curBound h
      if b' ≤ LIM48 then worklist2UB48 p tol48 fuel b' baseBound rest else none
    | .raiseLo lo b' =>
      let nb0 := max (curBound + max (1 : Int64) (fdivPos64 tol48 4)) (lo + tol48)
      let nBase := max baseBound (lo + tol48)
      if nb0 ≤ LIM48 then worklist2UB48 p tol48 fuel nb0 nBase ((d, b') :: rest) else none
    | .split ax b' =>
      let wx := b'.x.hi - b'.x.lo
      let wy := b'.y.hi - b'.y.lo
      if d == 0 || (wx ≤ (1 : Int64) && wy ≤ (1 : Int64)) then
        match faceLeafHi48 p b' with
        | some h =>
          let nb := max curBound h
          if nb ≤ LIM48 then worklist2UB48 p tol48 fuel nb baseBound rest else none
        | none => none
      else
        let useX := if ax == 0 then wx > (1 : Int64) else wy ≤ (1 : Int64)
        let (b1, b2) := if useX then
          let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
        else
          let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
        worklist2UB48 p tol48 fuel curBound baseBound ((d - 1, b1) :: (d - 1, b2) :: rest)

def faceSampleLo48 (p : FaceIv48) (ax ay : Int64) (cur : Int64) : Int64 :=
  if (0 : Int64) ≤ ax && (0 : Int64) ≤ ay && ax + ay ≤ piLo48 &&
     (!p.ordered || (ax ≤ ay && ax + ay + ay ≤ piLo48)) then
    let (ca, aa, ba) := evalFacePtCAB48 p ax ay
    if ca.isValid && aa.isValid && ba.isValid then
      let c1 := max ca.lo (ca.lo + aa.lo + ba.lo)
      if !p.noInt && aa.hi < (0 : Int64) && (0 : Int64) ≤ ba.lo &&
         (Iv48.add ba (Iv48.scale2 aa)).hi ≤ (0 : Int64) then
        match Iv48.div (Iv48.sq ba) (Iv48.scale4 aa) with
        | some qt =>
          let vi := Iv48.sub ca qt
          if vi.isValid then max cur (max c1 vi.lo) else max cur c1
        | none => max cur c1
      else max cur c1
    else cur
  else cur

def faceCoarseSweepUB48Aux (grid : Array FaceCell48) (p : FaceIv48) (tol48 : Int64)
    (maxDepth maxBoxes : Nat) : Nat → Nat → Int64 → Int64 → Option Int64
  | 0, _, curBound, _ => some curBound
  | rem + 1, i, curBound, baseBound =>
    if h : i < grid.size then
      let c := grid[i]
      let skip := p.ordered && (c.box.y.hi < c.box.x.lo || piHi48 < c.box.x.lo + c.box.y.lo + c.box.y.lo)
      if skip then faceCoarseSweepUB48Aux grid p tol48 maxDepth maxBoxes rem (i + 1) curBound baseBound
      else
        match faceBoxHi48 p c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2 c.c1_0 c.c1_1 c.c1_2 with
        | some hi =>
          if hi ≤ curBound then faceCoarseSweepUB48Aux grid p tol48 maxDepth maxBoxes rem (i + 1) curBound baseBound
          else
            let hiCap := baseBound + fdivPos64 tol48 2
            match faceStepWithTrigUB48 p curBound hiCap c.box c.s0 c.s1 c.s2 c.s0sq c.s1sq c.s2sq c.area2
                    c.s2f c.s2fsq c.area2f c.c2_0 c.s2_0 c.c1_0 c.c2_1 c.s2_1 c.c1_1 c.c2_2 c.s2_2 c.c1_2 with
            | .ok => faceCoarseSweepUB48Aux grid p tol48 maxDepth maxBoxes rem (i + 1) curBound baseBound
            | .raiseHi h1 =>
              let nb := max curBound h1
              if nb ≤ LIM48 then faceCoarseSweepUB48Aux grid p tol48 maxDepth maxBoxes rem (i + 1) nb baseBound else none
            | .raiseLo lo b' =>
              let nb := max (curBound + max (1 : Int64) (fdivPos64 tol48 4)) (lo + tol48)
              let nBase := max baseBound (lo + tol48)
              if nb ≤ LIM48 then
                match worklist2UB48 p tol48 maxBoxes nb nBase [(maxDepth, b')] with
                | some (nb2, nBase2) => faceCoarseSweepUB48Aux grid p tol48 maxDepth maxBoxes rem (i + 1) nb2 nBase2
                | none => none
              else none
            | .split ax b' =>
              let (b1, b2) := if ax == 0 then
                let (x1, x2) := b'.x.split; (⟨x1, b'.y⟩, ⟨x2, b'.y⟩)
              else
                let (y1, y2) := b'.y.split; (⟨b'.x, y1⟩, ⟨b'.x, y2⟩)
              match worklist2UB48 p tol48 maxBoxes curBound baseBound [(maxDepth, b1), (maxDepth, b2)] with
              | some (nb2, nBase2) => faceCoarseSweepUB48Aux grid p tol48 maxDepth maxBoxes rem (i + 1) nb2 nBase2
              | none => none
        | none => none
    else some curBound

def solveFaceUpper48 (p : FaceIv48) (tol48 : Int64) (maxDepth maxBoxes : Nat) : Option Int64 :=
  if !p.valid || tol48 ≤ (0 : Int64) then none
  else
    let third := fdivPos64 piLo48 3
    let fourth := fdivPos64 piLo48 4
    let sixth := fdivPos64 piLo48 6
    let l0 := p.p2Pi.lo
    let l1 := faceSampleLo48 p third third l0
    let l2 := faceSampleLo48 p fourth fourth l1
    let l3 := faceSampleLo48 p sixth sixth l2
    let l4 := faceSampleLo48 p sixth third l3
    let l5 := faceSampleLo48 p third sixth l4
    let l6 := faceSampleLo48 p (fourth + fourth) fourth l5
    let l7 := faceSampleLo48 p fourth (fourth + fourth) l6
    let initBound := max p.cMaxHi48 (l7 + tol48)
    if initBound ≤ LIM48 then
      faceCoarseSweepUB48Aux faceCoarseGrid48 p tol48 maxDepth maxBoxes faceCoarseGrid48.size 0 initBound initBound
    else none

/-- Fast 1-pass monotone upper bound for `BoundaryIv48` diagonal (`x_i = x_j, δ = 0`). -/
def boundaryDiagStepUB48 (p : BoundaryIv48) (negMinPPi48 : Iv48) (bound48 hiCap48 : Int64) (b : Box1_48) : UBStepRes Box1_48 :=
  if b.x.hi < b.x.lo then .ok
  else
    match evalSBetaIv48 p b.x with
    | none => .split 0 b
    | some bx =>
      let dp1 := Iv48.sub p.p1i p.p1j
      let dp2 := Iv48.sub p.p2i p.p2j
      let wSum := Iv48.add p.wi p.wj
      let sCl : Iv48 := ⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩
      let qv := Iv48.quadRange dp2 dp1 sCl
      let nat := Iv48.add (Iv48.add negMinPPi48 qv) (Iv48.mul wSum (Iv48.sub bx.beta p.alpha))
      if !nat.isValid then .split 0 b
      else if nat.hi ≤ bound48 then .ok
      else
        let gS := Iv48.add dp1 (Iv48.mul (Iv48.scale2 dp2) bx.s)
        let gx := Iv48.add (Iv48.mul gS bx.dsdx) (Iv48.mul wSum bx.dbdx)
        if !gx.isValid then .split 0 b
        else
          let ax := Iv48.mvtAnchor b.x gx
          let rx := Iv48.mvtRem b.x gx ax
          match evalSBetaPt48 p ax with
          | none => .split 0 b
          | some pt =>
            let va := Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pt.s)) (Iv48.mul dp1 pt.s)))
              (Iv48.mul wSum (Iv48.sub pt.beta p.alpha))
            if rx != OVERFLOW48 && va.isValid && va.hi + rx ≤ bound48 then .ok
            else if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && va.isValid && bound48 + (2 : Int64) < va.lo then
              .raiseLo va.lo b
            else if (0 : Int64) ≤ ax && ax ≤ p.dMax.hi && va.isValid && bound48 + (2 : Int64) < va.lo then
              match evalSBetaPt48 p (min ax p.dMax.lo) with
              | some pf =>
                let vf := Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq pf.s)) (Iv48.mul dp1 pf.s)))
                  (Iv48.mul wSum (Iv48.sub pf.beta p.alpha))
                if vf.isValid && bound48 + (2 : Int64) < vf.lo then .raiseLo vf.lo b
                else if rx != OVERFLOW48 && va.isValid && va.hi + rx ≤ hiCap48 then .raiseHi (va.hi + rx)
                else .split 0 b
              | none => .split 0 b
            else if rx != OVERFLOW48 && va.isValid && va.hi + rx ≤ hiCap48 then
              .raiseHi (va.hi + rx)
            else .split 0 b

def worklist1UB48 (p : BoundaryIv48) (negMinPPi48 : Iv48) (tol48 : Int64) :
    Nat → Int64 → Int64 → List (Nat × Box1_48) → Option Int64
  | _, curBound, _, [] => some curBound
  | 0, _, _, _ => none
  | fuel + 1, curBound, baseBound, (d, b) :: rest =>
    let hiCap := baseBound + fdivPos64 tol48 2
    match boundaryDiagStepUB48 p negMinPPi48 curBound hiCap b with
    | .ok => worklist1UB48 p negMinPPi48 tol48 fuel curBound baseBound rest
    | .raiseHi h =>
      let nb := max curBound h
      if nb ≤ LIM48 then worklist1UB48 p negMinPPi48 tol48 fuel nb baseBound rest else none
    | .raiseLo lo b' =>
      let nb := max (curBound + max (1 : Int64) (fdivPos64 tol48 4)) (lo + tol48)
      let nBase := max baseBound (lo + tol48)
      if nb ≤ LIM48 then worklist1UB48 p negMinPPi48 tol48 fuel nb nBase ((d, b') :: rest) else none
    | .split _ b' =>
      if d == 0 || b'.x.hi - b'.x.lo ≤ (1 : Int64) then
        match evalSBetaIv48 p b'.x with
        | some bx =>
          let dp1 := Iv48.sub p.p1i p.p1j
          let dp2 := Iv48.sub p.p2i p.p2j
          let wSum := Iv48.add p.wi p.wj
          let sCl : Iv48 := ⟨bx.s.lo, min bx.s.hi p.sMax.hi⟩
          let nat := Iv48.add (Iv48.add negMinPPi48 (Iv48.quadRange dp2 dp1 sCl))
            (Iv48.mul wSum (Iv48.sub bx.beta p.alpha))
          if nat.isValid then
            let nb := max curBound nat.hi
            if nb ≤ LIM48 then worklist1UB48 p negMinPPi48 tol48 fuel nb baseBound rest else none
          else none
        | none => none
      else
        let (x1, x2) := b'.x.split
        worklist1UB48 p negMinPPi48 tol48 fuel curBound baseBound ((d - 1, ⟨x1⟩) :: (d - 1, ⟨x2⟩) :: rest)

def evalDiagUpperRaw (sp : BoundarySpec) (p : BoundaryIv) (p48 : BoundaryIv48) (tol48 : Int64) : Option Int64 :=
  let wSumQ := ratAdd sp.wi sp.wj
  if wSumQ.num == 0 then
    let dp1 := ratSub sp.p1i sp.p1j
    let dp2 := ratSub sp.p2i sp.p2j
    let q := mkRat sp.qNum sp.qDen.toNat
    let s0 := ratSub q (mkRat 1 1)
    let v0 := FixedIv.add p.negMinPPi (FixedIv.ofRat (ratAdd (ratMul dp1 s0) (ratMul dp2 (ratMul s0 s0))))
    let v1 := FixedIv.add p.negMinPPi (FixedIv.add (FixedIv.mul (FixedIv.ofRat dp1) p.sMax)
      (FixedIv.mul (FixedIv.ofRat dp2) (FixedIv.sq p.sMax)))
    let hi64 : Int :=
      if 0 ≤ dp2.num then max v0.hi v1.hi
      else
        let vStarQ := ratDiv (ratNeg (ratMul dp1 dp1)) (ratMul (mkRat 4 1) dp2)
        let vStar := FixedIv.add p.negMinPPi (FixedIv.ofRat vStarQ)
        let g0 := ratAdd dp1 (ratMul (mkRat 2 1) (ratMul dp2 s0))
        if g0.num ≤ 0 then v0.hi
        else
          let g1 := FixedIv.add (FixedIv.ofRat dp1) (FixedIv.mul (FixedIv.ofRat (ratMul (mkRat 2 1) dp2)) p.sMax)
          if 0 ≤ g1.lo then v1.hi else vStar.hi
    let h48 := cdivPos hi64 65536
    if -2305843009213693952 ≤ h48 && h48 ≤ 2305843009213693952 then some (Int64.ofInt h48) else none
  else
    let negMinPPi48 := Iv48.ofFixedIv p.negMinPPi
    if !negMinPPi48.isValid then none
    else
      let dp1 := Iv48.sub p48.p1i p48.p1j
      let dp2 := Iv48.sub p48.p2i p48.p2j
      let wSum := Iv48.add p48.wi p48.wj
      let xs : List Int64 := [0, fdivPos64 p48.dMax.lo 4, fdivPos64 p48.dMax.lo 2,
                              fdivPos64 (p48.dMax.lo * 3) 4, p48.dMax.lo]
      let seedOpt := xs.foldl (fun (acc : Option Int64) x =>
        match evalSBetaPt48 p48 x with
        | some pt =>
          let ps : Iv48 := ⟨pt.s.lo, min pt.s.hi p48.sMax.hi⟩
          let v := Iv48.add (Iv48.add negMinPPi48 (Iv48.add (Iv48.mul dp2 (Iv48.sq ps)) (Iv48.mul dp1 ps)))
            (Iv48.mul wSum (Iv48.sub pt.beta p48.alpha))
          if v.isValid then
            match acc with
            | none => some v.lo
            | some a => some (max a v.lo)
          else acc
        | none => acc) none
      let init := match seedOpt with | some lo => lo + tol48 | none => NEG_LIM48
      if init ≤ LIM48 then
        worklist1UB48 p48 negMinPPi48 tol48 1024 init init [(32, ⟨⟨0, p48.dMax.hi⟩⟩)]
      else none

@[inline] def boundaryNatHi48 (p : BoundaryIv48)
    (si sj bi bj dIv r2cl ell : Iv48) (branch : Nat) (etaIv : Iv48) : Option Int64 :=
  let scIv := Iv48.sincIv dIv
  let halfProd := Iv48.half (Iv48.mul (Iv48.mul si sj) scIv)
  let phiI := p.qPhiI.eval si
  let phiJ := p.qPhiJ.eval sj
  let psiI := Iv48.mul p.wi (Iv48.sub bi p.alpha)
  let psiJ := Iv48.mul p.wj (Iv48.sub bj p.alpha)
  let phiPsi := Iv48.add (Iv48.sub phiI phiJ) (Iv48.add psiI psiJ)
  let evalWith (dCoeff0 edge : Iv48) : Option Int64 :=
    let angMinusArea :=
      if branch == 2 then
        Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pi) dCoeff0) dIv) p.negPiPi)
          (Iv48.mul p.dpIJ etaIv)
      else
        Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pj) dCoeff0) dIv) p.negPjPi)
          (Iv48.mul p.dpJI etaIv)
    let tot := Iv48.add (Iv48.add angMinusArea edge) phiPsi
    if tot.isValid then some tot.hi else none
  let h0 := evalWith halfProd (p.qEdge.eval ell)
  let h1 :=
    if (0 : Int64) < p.le.lo then
      let (leEff, edgeLx) :=
        if (0 : Int64) ≤ p.lx.lo then
          (p.le, Iv48.mul (Iv48.neg p.lx) (Iv48.quarter r2cl))
        else
          (Iv48.add p.le (Iv48.mul ⟨p.lx.lo, p.lx.lo⟩ ⟨ell.hi, ell.hi⟩), Iv48.zero)
      if leEff.isValid && (0 : Int64) < leEff.lo then
        let sincHalf : Iv48 := ⟨Iv48.sincLo (cdivPos64 dIv.hi 2), S48⟩
        let sqrtSiSj := match Iv48.sqrt (Iv48.mul si sj) with | some v => v | none => Iv48.zero
        let leFactor := Iv48.half (Iv48.mul leEff (Iv48.mul sqrtSiSj sincHalf))
        let h1a := evalWith (Iv48.add halfProd leFactor) edgeLx
        let h1b :=
          if p.symPhi then
            let sHull := Iv48.hull si sj
            let phi' := Iv48.add p.p1i (Iv48.mul (Iv48.scale2 p.p2i) sHull)
            let cap := fdivPos64 ((3 : Int64) * leEff.lo) 10
            if phi'.isValid && phi'.absMaxU ≤ cap.toUInt64 then
              let leFactor45 := Iv48.divPosU64 (Iv48.scale4 leFactor) 5
              let dCoeffSym := Iv48.add halfProd leFactor45
              let angSym :=
                if branch == 2 then
                  Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pi) dCoeffSym) dIv) p.negPiPi)
                    (Iv48.mul p.dpIJ etaIv)
                else
                  Iv48.add (Iv48.add (Iv48.mul (Iv48.sub (Iv48.add p.L p.pj) dCoeffSym) dIv) p.negPjPi)
                    (Iv48.mul p.dpJI etaIv)
              let totSym := Iv48.add (Iv48.add angSym edgeLx) (Iv48.add psiI psiJ)
              if totSym.isValid then some totSym.hi else none
            else none
          else none
        match h1a, h1b with
        | some a, some b => some (min a b)
        | some a, none => some a
        | none, some b => some b
        | none, none => none
      else none
    else none
  match h0, h1 with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

def tryClampedFeasLo48 (p : BoundaryIv48) (bound48 : Int64) (branch : Nat)
    (ax ay zLo zHi : Int64) : Option Int64 :=
  if ax < (0 : Int64) || p.dMax.hi < ax || ay < (0 : Int64) || p.dMax.hi < ay then none
  else
    let axF := min ax p.dMax.lo
    let ayF := min ay p.dMax.lo
    match evalSBetaPt48 p axF, evalSBetaPt48 p ayF with
    | some pti, some ptj =>
      let dHiF := min piLo48 (pti.beta.lo + p.cutTermLo + ptj.beta.lo)
      let dLoF := if p.enforceLo then
        max (0 : Int64) (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
      else (0 : Int64)
      if dHiF < dLoF then none
      else
        let zF := max dLoF (min dHiF (fdivPos64 (zLo + zHi) 2))
        let brUse := if branch == 0 then 1 else branch
        match evalBoundaryAnchorPts48 p brUse pti ptj ⟨zF, zF⟩ with
        | some (vF, r2F) =>
          if r2F.hi ≤ p.lMaxSq.lo && bound48 + (2 : Int64) < vF.lo then some vF.lo else none
        | none => none
    | _, _ => none

def boundaryStepBoxUB48 (p : BoundaryIv48) (bound48 hiCap48 : Int64) (b : Box3_48) : UBStepRes Box3_48 :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo || b.z.hi < b.z.lo then .ok
  else if b.z.hi < (0 : Int64) || p.dMax.hi < b.x.lo || p.dMax.hi < b.y.lo then .ok
  else
    let bx : Iv48 := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
    let by_ : Iv48 := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
    match evalSBetaIv48 p bx, evalSBetaIv48 p by_ with
    | none, _ | _, none => .split (widestAxis3 b) b
    | some bi, some bj =>
      let dAngLo := bi.beta.lo + p.cutTermLo + bj.beta.lo
      let dAngHi := min piHi48 (bi.beta.hi + p.cutTermHi + bj.beta.hi)
      let dLoAng := if p.enforceLo then
        max (0 : Int64) (max (bi.beta.lo - bj.beta.hi) (bj.beta.lo - bi.beta.hi))
      else (0 : Int64)
      let dLoHi := if p.enforceLo then
        max (0 : Int64) (max (bi.beta.hi - bj.beta.lo) (bj.beta.hi - bi.beta.lo))
      else (0 : Int64)
      let zLo0 := max b.z.lo dLoAng
      let zHi0 := min b.z.hi dAngHi
      if zHi0 < zLo0 then .ok
      else
        let sd2HiVal : Int64 := min S48 (cdivPos64 zHi0 2)
        let dsMax : Int64 := max (absU64 (bi.s.hi - bj.s.lo)).toInt64 (absU64 (bj.s.hi - bi.s.lo)).toInt64
        let r2Est := Iv48.add (Iv48.sq ⟨dsMax, dsMax⟩)
          (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) (Iv48.sq ⟨sd2HiVal, sd2HiVal⟩)))
        let dLenRes : Option (Int64 × Int64 × Bool) :=
          if r2Est.isValid && r2Est.hi ≤ p.lMaxSq.lo then some (piHi48, piHi48, false)
          else computeDLenBounds48 p bi bj
        match dLenRes with
        | none => .ok
        | some (dLenLo, dLenHi, dLenSmooth) =>
          let zHi := min zHi0 dLenHi
          if zHi < zLo0 then .ok
          else
            let zIv : Iv48 := ⟨zLo0, zHi⟩
            let b' : Box3_48 := ⟨b.x, b.y, zIv⟩
            let (sd, cd) := Iv48.sinCosIv zIv
            let sd2 := Iv48.sin (Iv48.half zIv)
            let sd2sq := Iv48.sq sd2
            let ds := Iv48.sub bi.s bj.s
            let r2 := Iv48.add (Iv48.sq ds) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) sd2sq))
            if !r2.isValid then .split (widestAxis3 b') b'
            else if p.lMaxSq.hi < r2.lo then .ok
            else
              let r2cl := Iv48.clamp r2 0 p.lMaxSq.hi
              match Iv48.sqrt (Iv48.quarter r2cl) with
              | none => .split (widestAxis3 b') b'
              | some ell =>
                let dxi := Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s sd2sq))
                let dxj := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s sd2sq))
                let dyi := Iv48.mul bj.s sd
                let dyj := Iv48.mul bi.s sd
                let (branch, etaAng0) := evalEtaBranch48 dxi dxj dyi dyj r2
                let etaAng :=
                  if branch == 0 then
                    match diagEtaClamp48 p bx by_ (min bi.s.lo bj.s.lo) zIv.hi with
                    | some cl => cl
                    | none => etaAng0
                  else etaAng0
                if boundaryNatOk48 p bound48 bi.s bj.s bi.beta bj.beta zIv r2cl ell branch etaAng ||
                   dMaxCornerDomOk48 p bx by_ bi bj zIv r2cl ell then .ok
                else if branch != 0 && (0 : Int64) ≤ zIv.lo && zIv.hi ≤ piLo48 then
                    let rIvOpt := if r2.hi ≤ p.lMaxSq.hi then some (Iv48.scale2 ell) else Iv48.sqrt r2
                    match rIvOpt with
                    | none => .split (widestAxis3 b') b'
                    | some rIv =>
                      match evalGrad3_48 p bi bj sd cd dxi dxj dyi dyj r2 rIv with
                      | none => .split (widestAxis3 b') b'
                      | some (gxi, gxj, gd) =>
                        let zTrim : Iv48 :=
                          if (0 : Int64) ≤ gd.lo then
                            ⟨max zLo0 (min zHi (min dAngLo dLenLo)), zHi⟩
                          else if gd.hi ≤ (0 : Int64) then
                            ⟨zLo0, min zHi (max zLo0 dLoHi)⟩
                          else zIv
                        let bTrim : Box3_48 := ⟨b.x, b.y, zTrim⟩
                        let defAx2 := if bx.hi - bx.lo ≥ by_.hi - by_.lo then 0 else 1
                        if zTrim.lo == zTrim.hi then
                          let zFlat := zTrim.lo
                          match resolveSurfGrad48 p branch bi bj ds zIv zTrim gxi gxj gd sd r2 (zIv.lo < zIv.hi) with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, _, _, _) =>
                          if !(gxiS.isValid && gxjS.isValid) then .split defAx2 bTrim
                          else
                            let ax := Iv48.mvtAnchor bx gxiS
                            let ay := Iv48.mvtAnchor by_ gxjS
                            let rx := Iv48.mvtRem bx gxiS ax
                            let ry := Iv48.mvtRem by_ gxjS ay
                            let splitAx := if le128U (Iv48.splitScore by_ gxjS) (Iv48.splitScore bx gxiS) then 0 else 1
                            match evalBoundaryAnchor48 p branch ax ay zTrim with
                            | some (va, r2a) =>
                              let okRem := rx != OVERFLOW48 && ry != OVERFLOW48
                              let leafHi := va.hi + rx + ry
                              if okRem && leafHi ≤ bound48 then .ok
                              else
                                let feas :=
                                  if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                     (0 : Int64) ≤ zFlat && zFlat ≤ piLo48 && r2a.hi ≤ p.lMaxSq.lo then
                                    match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                    | some pti, some ptj =>
                                      let dHiF := pti.beta.lo + p.cutTermLo + ptj.beta.lo
                                      let dLoF := if p.enforceLo then
                                        max (0 : Int64) (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
                                      else (0 : Int64)
                                      dLoF ≤ zFlat && zFlat ≤ dHiF
                                    | _, _ => false
                                  else false
                                if feas && bound48 + (2 : Int64) < va.lo then .raiseLo va.lo bTrim
                                else if bound48 + (2 : Int64) < va.lo then
                                  match tryClampedFeasLo48 p bound48 branch ax ay zFlat zFlat with
                                  | some lo => .raiseLo lo bTrim
                                  | none => if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi else .split splitAx bTrim
                                else if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi
                                else .split splitAx bTrim
                            | none => .split splitAx bTrim
                        else if (0 : Int64) ≤ gd.lo && dAngLo ≤ zHi && dAngHi ≤ piLo48 &&
                                (dAngHi ≤ dLenLo || dAngHi ≤ zHi) then
                          let zSurf : Iv48 := ⟨dAngLo, dAngHi⟩
                          match resolveSurfGrad48 p branch bi bj ds zIv zSurf gxi gxj gd sd r2 with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, gdS, _, r2S) =>
                          if !((0 : Int64) ≤ gdS.lo) then .split defAx2 bTrim
                          else
                            let bNext : Box3_48 :=
                              if r2S.isValid && r2S.hi ≤ p.lMaxSq.lo then ⟨b.x, b.y, zSurf⟩ else bTrim
                            let tgx := Iv48.add gxiS (Iv48.mul gdS bi.dbdx)
                            let tgy := Iv48.add gxjS (Iv48.mul gdS bj.dbdx)
                            if !(tgx.isValid && tgy.isValid) then .split defAx2 bNext
                            else
                              let ax := Iv48.mvtAnchor bx tgx
                              let ay := Iv48.mvtAnchor by_ tgy
                              let rx := Iv48.mvtRem bx tgx ax
                              let ry := Iv48.mvtRem by_ tgy ay
                              let splitAx := if le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1
                              if p.corner2AlphaOk && ax == p.dMax.hi && ay == p.dMax.hi &&
                                 rx == (0 : Int64) && ry == (0 : Int64) then .ok
                              else
                                match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                | some pti, some ptj =>
                                  let dzA : Iv48 := ⟨pti.beta.lo + p.cutTermLo + ptj.beta.lo,
                                                     min piLo48 (pti.beta.hi + p.cutTermHi + ptj.beta.hi)⟩
                                  match evalBoundaryAnchorPts48 p branch pti ptj dzA with
                                  | some (va, r2a) =>
                                    let okRem := rx != OVERFLOW48 && ry != OVERFLOW48
                                    let leafHi := va.hi + rx + ry
                                    if okRem && leafHi ≤ bound48 then .ok
                                    else if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                            r2a.hi ≤ p.lMaxSq.lo && dzA.hi ≤ piLo48 && bound48 + (2 : Int64) < va.lo then
                                      .raiseLo va.lo bNext
                                    else if bound48 + (2 : Int64) < va.lo then
                                      match tryClampedFeasLo48 p bound48 branch ax ay dzA.lo dzA.hi with
                                      | some lo => .raiseLo lo bNext
                                      | none => if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi else .split splitAx bNext
                                    else if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi
                                    else .split splitAx bNext
                                  | none => .split splitAx bNext
                                | _, _ => .split splitAx bNext
                        else if (0 : Int64) ≤ gd.lo && dLenSmooth && dLenLo ≤ zHi &&
                                (dLenHi ≤ dAngLo || dLenHi ≤ zHi) then
                          let zSurf : Iv48 := ⟨dLenLo, dLenHi⟩
                          match resolveSurfGrad48 p branch bi bj ds zIv zSurf gxi gxj gd sd r2 with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, gdS, sdS, _) =>
                          if !((0 : Int64) ≤ gdS.lo && (0 : Int64) < sdS.lo) then .split defAx2 bTrim
                          else
                            let bNext : Box3_48 := if dLenHi ≤ dAngLo then ⟨b.x, b.y, zSurf⟩ else bTrim
                            let si2 := Iv48.sq bi.s
                            let sj2 := Iv48.sq bj.s
                            let denI := Iv48.scale2 (Iv48.mul (Iv48.mul si2 bj.s) sdS)
                            let denJ := Iv48.scale2 (Iv48.mul (Iv48.mul sj2 bi.s) sdS)
                            let numI := Iv48.neg (Iv48.add (Iv48.sub si2 sj2) p.lMaxSq)
                            let numJ := Iv48.neg (Iv48.add (Iv48.sub sj2 si2) p.lMaxSq)
                            match Iv48.div numI denI, Iv48.div numJ denJ with
                            | some ddi, some ddj =>
                              let tgx := Iv48.add gxiS (Iv48.mul (Iv48.mul gdS ddi) bi.dsdx)
                              let tgy := Iv48.add gxjS (Iv48.mul (Iv48.mul gdS ddj) bj.dsdx)
                              if !(tgx.isValid && tgy.isValid) then .split defAx2 bNext
                              else
                                let ax := Iv48.mvtAnchor bx tgx
                                let ay := Iv48.mvtAnchor by_ tgy
                                let rx := Iv48.mvtRem bx tgx ax
                                let ry := Iv48.mvtRem by_ tgy ay
                                let splitAx := if le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1
                                match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                | some pti, some ptj =>
                                  let cNum := Iv48.sub (Iv48.add (Iv48.sq pti.s) (Iv48.sq ptj.s)) p.lMaxSq
                                  let cDen := Iv48.scale2 (Iv48.mul pti.s ptj.s)
                                  match Iv48.div cNum cDen with
                                  | some cA =>
                                    match Iv48.acos (Iv48.clampUnit cA) with
                                    | some dzA =>
                                      match evalBoundaryAnchorPts48 p branch pti ptj dzA with
                                      | some (va, _) =>
                                        let okRem := rx != OVERFLOW48 && ry != OVERFLOW48
                                        let leafHi := va.hi + rx + ry
                                        if okRem && leafHi ≤ bound48 then .ok
                                        else if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                                cA.hi < S48 && -S48 < cA.lo &&
                                                dzA.hi ≤ pti.beta.lo + p.cutTermLo + ptj.beta.lo &&
                                                (!p.enforceLo || max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo) ≤ dzA.lo) &&
                                                bound48 + (2 : Int64) < va.lo then
                                          .raiseLo va.lo bNext
                                        else if bound48 + (2 : Int64) < va.lo then
                                          match tryClampedFeasLo48 p bound48 branch ax ay dzA.lo dzA.hi with
                                          | some lo => .raiseLo lo bNext
                                          | none => if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi else .split splitAx bNext
                                        else if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi
                                        else .split splitAx bNext
                                      | none => .split splitAx bNext
                                    | none => .split splitAx bNext
                                  | none => .split splitAx bNext
                                | _, _ => .split splitAx bNext
                            | _, _ => .split defAx2 bNext
                        else if p.enforceLo && gd.hi ≤ (0 : Int64) &&
                                ((by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo)) ||
                                 (bx.hi ≤ by_.lo && (by_.hi ≤ p.dMax.lo || bi.beta.hi ≤ bj.beta.lo))) &&
                                zLo0 ≤ dLoHi then
                          let zSurf : Iv48 := ⟨dLoAng, dLoHi⟩
                          match resolveSurfGrad48 p branch bi bj ds zIv zSurf gxi gxj gd sd r2 with
                          | none => .split defAx2 bTrim
                          | some (gxiS, gxjS, gdS, _, _) =>
                          if !(gdS.hi ≤ (0 : Int64)) then .split defAx2 bTrim
                          else
                            let bNext : Box3_48 := ⟨b.x, b.y, zSurf⟩
                            let sgn : Int64 := if by_.hi ≤ bx.lo && (bx.hi ≤ p.dMax.lo || bj.beta.hi ≤ bi.beta.lo) then (1 : Int64) else (-1 : Int64)
                            let tgx := Iv48.add gxiS (Iv48.scaleInt sgn (Iv48.mul gdS bi.dbdx))
                            let tgy := Iv48.add gxjS (Iv48.scaleInt (-sgn) (Iv48.mul gdS bj.dbdx))
                            if !(tgx.isValid && tgy.isValid) then .split defAx2 bNext
                            else
                              let ax := Iv48.mvtAnchor bx tgx
                              let ay := Iv48.mvtAnchor by_ tgy
                              let rx := Iv48.mvtRem bx tgx ax
                              let ry := Iv48.mvtRem by_ tgy ay
                              let splitAx := if le128U (Iv48.splitScore by_ tgy) (Iv48.splitScore bx tgx) then 0 else 1
                              match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                              | some pti, some ptj =>
                                let dzA := Iv48.clampNonneg
                                  (if (0 : Int64) < sgn then Iv48.sub pti.beta ptj.beta else Iv48.sub ptj.beta pti.beta)
                                match evalBoundaryAnchorPts48 p branch pti ptj dzA with
                                | some (va, r2a) =>
                                  let okRem := rx != OVERFLOW48 && ry != OVERFLOW48
                                  let leafHi := va.hi + rx + ry
                                  if okRem && leafHi ≤ bound48 then .ok
                                  else if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                          r2a.hi ≤ p.lMaxSq.lo && bound48 + (2 : Int64) < va.lo then
                                    .raiseLo va.lo bNext
                                  else if bound48 + (2 : Int64) < va.lo then
                                    match tryClampedFeasLo48 p bound48 branch ax ay dzA.lo dzA.hi with
                                    | some lo => .raiseLo lo bNext
                                    | none => if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi else .split splitAx bNext
                                  else if okRem && leafHi ≤ hiCap48 then .raiseHi leafHi
                                  else .split splitAx bNext
                                | none => .split splitAx bNext
                              | _, _ => .split splitAx bNext
                        else
                          let ax := Iv48.mvtAnchor bx gxi
                          let ay := Iv48.mvtAnchor by_ gxj
                          let az := Iv48.mvtAnchor zTrim gd
                          let rx := Iv48.mvtRem bx gxi ax
                          let ry := Iv48.mvtRem by_ gxj ay
                          let rz := Iv48.mvtRem zTrim gd az
                          let scX := Iv48.splitScore bx gxi
                          let scY := Iv48.splitScore by_ gxj
                          let scZ := Iv48.splitScore zTrim gd
                          let splitAx :=
                            if le128U scY scX && le128U scZ scX then 0
                            else if le128U scZ scY then 1 else 2
                          match evalBoundaryAnchor48 p branch ax ay ⟨az, az⟩ with
                          | some (va, r2a) =>
                            let okRem := rx != OVERFLOW48 && ry != OVERFLOW48 && rz != OVERFLOW48
                            let leafHiOpt := if okRem then Iv48.checkedSum4 va.hi rx ry rz else none
                            let okLeaf : Bool := match leafHiOpt with | some h => decide (h ≤ bound48) | none => false
                            if okLeaf then .ok
                            else
                              let feas :=
                                if (0 : Int64) ≤ ax && ax ≤ p.dMax.lo && (0 : Int64) ≤ ay && ay ≤ p.dMax.lo &&
                                   (0 : Int64) ≤ az && az ≤ piLo48 && r2a.hi ≤ p.lMaxSq.lo then
                                  match evalSBetaPt48 p ax, evalSBetaPt48 p ay with
                                  | some pti, some ptj =>
                                    let dHiF := pti.beta.lo + p.cutTermLo + ptj.beta.lo
                                    let dLoF := if p.enforceLo then
                                      max (0 : Int64) (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
                                    else (0 : Int64)
                                    dLoF ≤ az && az ≤ dHiF
                                  | _, _ => false
                                else false
                              if feas && bound48 + (2 : Int64) < va.lo then .raiseLo va.lo bTrim
                              else if bound48 + (2 : Int64) < va.lo then
                                match tryClampedFeasLo48 p bound48 branch ax ay az az with
                                | some lo => .raiseLo lo bTrim
                                | none =>
                                  match leafHiOpt with
                                  | some h => if h ≤ hiCap48 then .raiseHi h else .split splitAx bTrim
                                  | none => .split splitAx bTrim
                              else
                                match leafHiOpt with
                                | some h => if h ≤ hiCap48 then .raiseHi h else .split splitAx bTrim
                                | none => .split splitAx bTrim
                          | none => .split splitAx bTrim
                  else .split (widestAxis3 b') b'

def boundaryLeafHi48 (p : BoundaryIv48) (b : Box3_48) : Option Int64 :=
  let bx : Iv48 := ⟨b.x.lo, min b.x.hi p.dMax.hi⟩
  let by_ : Iv48 := ⟨b.y.lo, min b.y.hi p.dMax.hi⟩
  match evalSBetaIv48 p bx, evalSBetaIv48 p by_ with
  | some bi, some bj =>
    let sd := Iv48.sin b.z
    let sd2 := Iv48.sin (Iv48.half b.z)
    let sd2sq := Iv48.sq sd2
    let ds := Iv48.sub bi.s bj.s
    let r2 := Iv48.add (Iv48.sq ds) (Iv48.scale4 (Iv48.mul (Iv48.mul bi.s bj.s) sd2sq))
    if !r2.isValid then none
    else if p.lMaxSq.hi < r2.lo then some NEG_LIM48
    else
      let r2cl := Iv48.clamp r2 0 p.lMaxSq.hi
      match Iv48.sqrt (Iv48.quarter r2cl) with
      | none => none
      | some ell =>
        let dxi := Iv48.add ds (Iv48.scale2 (Iv48.mul bj.s sd2sq))
        let dxj := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul bi.s sd2sq))
        let dyi := Iv48.mul bj.s sd
        let dyj := Iv48.mul bi.s sd
        let (br, ea0) := evalEtaBranch48 dxi dxj dyi dyj r2
        let ea := if br == 0 then (diagEtaClamp48 p bx by_ (min bi.s.lo bj.s.lo) b.z.hi).getD ea0 else ea0
        boundaryNatHi48 p bi.s bj.s bi.beta bj.beta b.z r2cl ell br ea
  | _, _ => none

def worklist3UB48 (p : BoundaryIv48) (tol48 : Int64) :
    Nat → Int64 → Int64 → List (Nat × Box3_48) → Option Int64
  | _, curBound, _, [] => some curBound
  | 0, _, _, _ => none
  | fuel + 1, curBound, baseBound, (d, b) :: rest =>
    let hiCap := baseBound + fdivPos64 tol48 2
    match boundaryStepBoxUB48 p curBound hiCap b with
    | .ok => worklist3UB48 p tol48 fuel curBound baseBound rest
    | .raiseHi h =>
      let nb := max curBound h
      if nb ≤ LIM48 then worklist3UB48 p tol48 fuel nb baseBound rest else none
    | .raiseLo lo b' =>
      let nb := max (curBound + max (1 : Int64) (fdivPos64 tol48 4)) (lo + tol48)
      let nBase := max baseBound (lo + tol48)
      if nb ≤ LIM48 then worklist3UB48 p tol48 fuel nb nBase ((d, b') :: rest) else none
    | .split ax b' =>
      let wx := b'.x.hi - b'.x.lo
      let wy := b'.y.hi - b'.y.lo
      let wz := b'.z.hi - b'.z.lo
      if d == 0 || (wx ≤ (1 : Int64) && wy ≤ (1 : Int64) && wz ≤ (1 : Int64)) then
        match boundaryLeafHi48 p b' with
        | some h =>
          if h ≤ curBound then worklist3UB48 p tol48 fuel curBound baseBound rest
          else
            let mx := fdivPos64 (b'.x.lo + b'.x.hi) 2
            let my := fdivPos64 (b'.y.lo + b'.y.hi) 2
            match tryClampedFeasLo48 p curBound 1 mx my b'.z.lo b'.z.hi with
            | some lo =>
              let nb := max (max curBound h) (lo + tol48)
              let nBase := max baseBound (lo + tol48)
              if nb ≤ LIM48 then worklist3UB48 p tol48 fuel nb nBase rest else none
            | none =>
              let nb := max curBound h
              if nb ≤ LIM48 then worklist3UB48 p tol48 fuel nb baseBound rest else none
        | none => none
      else
        let chosen :=
          if ax == 0 && wx > (1 : Int64) then 0
          else if ax == 1 && wy > (1 : Int64) then 1
          else if ax == 2 && wz > (1 : Int64) then 2
          else if wx ≥ wy && wx ≥ wz then 0
          else if wy ≥ wz then 1 else 2
        let (b1, b2) :=
          if chosen == 0 then let (x1, x2) := b'.x.split; (⟨x1, b'.y, b'.z⟩, ⟨x2, b'.y, b'.z⟩)
          else if chosen == 1 then let (y1, y2) := b'.y.split; (⟨b'.x, y1, b'.z⟩, ⟨b'.x, y2, b'.z⟩)
          else let (z1, z2) := b'.z.split; (⟨b'.x, b'.y, z1⟩, ⟨b'.x, b'.y, z2⟩)
        worklist3UB48 p tol48 fuel curBound baseBound ((d - 1, b1) :: (d - 1, b2) :: rest)

def sampleBndPt48 (p : BoundaryIv48) (pti ptj : SBetaPt48) (z : Int64) (cur : Int64) : Int64 :=
  if z < (0 : Int64) || piLo48 < z then cur
  else
    let dHiF := pti.beta.lo + p.cutTermLo + ptj.beta.lo
    let dLoF := if p.enforceLo then
      max (0 : Int64) (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo))
    else (0 : Int64)
    if z < dLoF || dHiF < z then cur
    else
      let sd := (Iv48.sinCosPt z).1
      let sd2 := (Iv48.sinCosPt (fdivPos64 z 2)).1
      let ds := Iv48.sub pti.s ptj.s
      let r2 := Iv48.clampNonneg (Iv48.add (Iv48.sq ds) (Iv48.scale4 (Iv48.mul (Iv48.mul pti.s ptj.s) (Iv48.sq sd2))))
      if !r2.isValid || r2.hi > p.lMaxSq.lo || r2.lo ≤ (0 : Int64) then cur
      else
        let dxi := Iv48.add ds (Iv48.scale2 (Iv48.mul ptj.s (Iv48.sq sd2)))
        let dxj := Iv48.add (Iv48.neg ds) (Iv48.scale2 (Iv48.mul pti.s (Iv48.sq sd2)))
        let dyi := Iv48.mul ptj.s sd
        let dyj := Iv48.mul pti.s sd
        let (br, _) := evalEtaBranch48 dxi dxj dyi dyj r2
        if br == 0 then cur
        else
          match evalBoundaryAnchorPts48 p br pti ptj ⟨z, z⟩ with
          | some (va, _) => if va.isValid then max cur va.lo else cur
          | none => cur

def seedBoundaryLo48Aux (p : BoundaryIv48) (pts : Array SBetaPt48) : Nat → Nat → Int64 → Int64
  | 0, _, cur => cur
  | rem + 1, i, cur =>
    if hi : i < pts.size then
      let pti := pts[i]
      let cur' := (List.range pts.size).foldl (fun acc j =>
        if hj : j < pts.size then
          let ptj := pts[j]
          let dLo := if p.enforceLo then max (0 : Int64) (max (pti.beta.hi - ptj.beta.lo) (ptj.beta.hi - pti.beta.lo)) else (0 : Int64)
          let dHi := min piLo48 (pti.beta.lo + p.cutTermLo + ptj.beta.lo)
          if dHi < dLo then acc
          else
            let a1 := sampleBndPt48 p pti ptj dHi acc
            let a2 := sampleBndPt48 p pti ptj dLo a1
            let a3 := sampleBndPt48 p pti ptj (fdivPos64 (dLo + dHi) 2) a2
            let cNum := Iv48.sub (Iv48.add (Iv48.sq pti.s) (Iv48.sq ptj.s)) p.lMaxSq
            let cDen := Iv48.scale2 (Iv48.mul pti.s ptj.s)
            match Iv48.div cNum cDen with
            | some cA =>
              if -S48 < cA.lo && cA.hi < S48 then
                match Iv48.acos (Iv48.clampUnit cA) with
                | some dzL =>
                  let zL := max dLo (min dHi (dzL.lo - (4 : Int64)))
                  sampleBndPt48 p pti ptj zL a3
                | none => a3
              else a3
            | none => a3
        else acc) cur
      seedBoundaryLo48Aux p pts rem (i + 1) cur'
    else cur

def solveBoundaryUpper48 (sp : BoundarySpec) (p : BoundaryIv) (p48 : BoundaryIv48)
    (tol48 : Int64) (maxDepth maxBoxes : Nat) : Option Int64 :=
  if !p48.valid || tol48 ≤ (0 : Int64) then none
  else
    match evalDiagUpperRaw sp p p48 tol48 with
    | none => none
    | some diagHi =>
      let c2HiOpt : Option Int64 :=
        if p48.corner2AlphaOk then
          match n30Corner2AlphaIv sp with
          | some civ =>
            let h48 := cdivPos civ.hi 65536
            if -2305843009213693952 ≤ h48 && h48 ≤ 2305843009213693952 then some (max diagHi (Int64.ofInt h48))
            else none
          | none => none
        else some diagHi
      match c2HiOpt with
      | none => none
      | some c2Hi =>
        let xs : List Int64 := [0, fdivPos64 p48.dMax.lo 4, fdivPos64 p48.dMax.lo 2,
                                fdivPos64 (p48.dMax.lo * 3) 4, p48.dMax.lo]
        let pts : Array SBetaPt48 := xs.foldl (fun acc x =>
          match evalSBetaPt48 p48 x with
          | some pt => acc.push pt
          | none => acc) #[]
        let seedLo := seedBoundaryLo48Aux p48 pts pts.size 0 c2Hi
        let initBound := max c2Hi (seedLo + tol48)
        if initBound ≤ LIM48 then
          let dCap48 := min piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
          let root48 : Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
          worklist3UB48 p48 tol48 maxBoxes initBound initBound [(maxDepth, root48)]
        else none

def bisectBound48Aux (chk : Int64 → UInt8) (lo hi tol : Int64) : Nat → Option Int64
  | 0 => if chk hi == 0 then some hi else none
  | fuel + 1 =>
    if hi - lo ≤ tol then some hi
    else
      let mid := lo + fdivPos64 (hi - lo) 2
      if chk mid == 0 then bisectBound48Aux chk lo mid tol fuel
      else bisectBound48Aux chk mid hi tol fuel

def expandHi48Aux (chk : Int64 → UInt8) (cur step : Int64) : Nat → Option (Int64 × Int64)
  | 0 => none
  | fuel + 1 =>
    if LIM48 - step < cur then
      if chk LIM48 == 0 then some (cur, LIM48) else none
    else
      let hi := cur + step
      if chk hi == 0 then some (cur, hi)
      else
        let nStep := if step > fdivPos64 LIM48 2 then step else step + step
        expandHi48Aux chk hi nStep fuel

def solveFaceBisect48 (p48 : FaceIv48) (tol48 : Int64) : Option Int64 :=
  if !p48.valid || tol48 ≤ (0 : Int64) then none
  else
    let third := fdivPos64 piLo48 3
    let fourth := fdivPos64 piLo48 4
    let sixth := fdivPos64 piLo48 6
    let l0 := p48.p2Pi.lo
    let l1 := faceSampleLo48 p48 third third l0
    let l2 := faceSampleLo48 p48 fourth fourth l1
    let l3 := faceSampleLo48 p48 sixth sixth l2
    let l4 := faceSampleLo48 p48 sixth third l3
    let l5 := faceSampleLo48 p48 third sixth l4
    let l6 := faceSampleLo48 p48 (fourth + fourth) fourth l5
    let l7 := faceSampleLo48 p48 fourth (fourth + fourth) l6
    let lo0 := max p48.cMaxHi48 l7
    let chk := fun b => faceCoarseSweep48 p48 b 60 65536
    if chk lo0 == 0 then some lo0
    else
      match expandHi48Aux chk lo0 (max tol48 (fdivPos64 S48 1000)) 24 with
      | some (lo, hi) => bisectBound48Aux chk lo hi (max (1 : Int64) tol48) 32
      | none => none

def solveBoundaryBisect48 (sp : BoundarySpec) (p : BoundaryIv) (p48 : BoundaryIv48)
    (tol48 : Int64) : Option Int64 :=
  if !p48.valid || tol48 ≤ (0 : Int64) then none
  else
    match evalDiagUpperRaw sp p p48 tol48 with
    | none => none
    | some diagHi =>
      let c2HiOpt : Option Int64 :=
        if p48.corner2AlphaOk then
          match n30Corner2AlphaIv sp with
          | some civ =>
            let h48 := cdivPos civ.hi 65536
            if -2305843009213693952 ≤ h48 && h48 ≤ 2305843009213693952 then some (max diagHi (Int64.ofInt h48))
            else none
          | none => none
        else some diagHi
      match c2HiOpt with
      | none => none
      | some c2Hi =>
        let xs : List Int64 := [0, fdivPos64 p48.dMax.lo 4, fdivPos64 p48.dMax.lo 2,
                                fdivPos64 (p48.dMax.lo * 3) 4, p48.dMax.lo]
        let pts : Array SBetaPt48 := xs.foldl (fun acc x =>
          match evalSBetaPt48 p48 x with
          | some pt => acc.push pt
          | none => acc) #[]
        let lo0 := seedBoundaryLo48Aux p48 pts pts.size 0 c2Hi
        let dCap48 := min piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
        let root48 : Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
        let chk := fun b =>
          if b < c2Hi then 1
          else worklist3_48 (boundaryStepBox48 p48 b) 131072 [(64, root48)]
        if chk lo0 == 0 then some lo0
        else
          match expandHi48Aux chk lo0 (max tol48 (fdivPos64 S48 1000)) 24 with
          | some (lo, hi) => bisectBound48Aux chk lo hi (max (1 : Int64) tol48) 32
          | none => none

end Iv48Core


/-- Fast `Iv48` -> exact `S = 2^64` fallback dispatchers (`0` = ok, `1` = refuted, `2` = fallback to 64-bit). -/
@[noinline] def autoCheckFaceBudget (sp : FaceSpec) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  let p := sp.toIv
  if boundRaw < p.cMaxHi then false
  else
    let b48I := fdivPos boundRaw 65536
    let p48 := Iv48Core.toFaceIv48 p
    if p48.valid && -2305843009213693952 ≤ b48I && b48I ≤ 2305843009213693952 then
      let res := Iv48Core.faceCoarseSweep48 p48 (Int64.ofInt b48I) maxDepth maxBoxes
      if res == 0 then true
      else if res == 1 then false
      else autoCheckFaceBudget64 p boundRaw maxDepth (min maxBoxes 2048)
    else autoCheckFaceBudget64 p boundRaw maxDepth maxBoxes

@[noinline] def autoCheckFace (sp : FaceSpec) (boundRaw : Int) (depth : Nat) : Bool :=
  let maxDepth := max depth 52
  let maxBoxes := max 4096 (1 <<< min depth 14)
  autoCheckFaceBudget sp boundRaw maxDepth maxBoxes

@[noinline] def autoCheckBoundaryBudget (sp : BoundarySpec) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  match sp.toIv with
  | none => false
  | some p =>
    if !checkBoundaryDiag sp p boundRaw then false
    else
      let (corner2AlphaOk, corner2AlphaRefuted) : Bool × Bool :=
        match n30Corner2AlphaIv sp with
        | some civ => (decide (civ.hi ≤ boundRaw), decide (boundRaw < civ.lo) && ratLe (mkRat 4 1) sp.lMaxSq)
        | none => (false, false)
      if corner2AlphaRefuted then false
      else
        let b48I := fdivPos boundRaw 65536
        let p48 := Iv48Core.toBoundaryIv48 p corner2AlphaOk
        if p48.valid && -2305843009213693952 ≤ b48I && b48I ≤ 2305843009213693952 then
          let dCap48 := min Iv48Core.piHi48 (Int64.ofInt (2 + Int.ofNat p.cutMult) * p48.alpha.hi)
          let root48 : Iv48Core.Box3_48 := ⟨⟨0, p48.dMaxGrid⟩, ⟨0, p48.dMaxGrid⟩, ⟨0, dCap48⟩⟩
          let res := Iv48Core.worklist3_48 (Iv48Core.boundaryStepBox48 p48 (Int64.ofInt b48I)) maxBoxes [(maxDepth, root48)]
          if res == 0 then true
          else if res == 1 then false
          else autoCheckBoundaryBudget64 p boundRaw maxDepth (min maxBoxes 1024)
        else autoCheckBoundaryBudget64 p boundRaw maxDepth maxBoxes

@[noinline] def autoCheckBoundary (sp : BoundarySpec) (boundRaw : Int) (depth : Nat) : Bool :=
  let maxDepth := max depth 60
  let maxBoxes := max 8192 (1 <<< min depth 14)
  autoCheckBoundaryBudget sp boundRaw maxDepth maxBoxes

@[noinline] def autoCheckPadBudget (sp : PadSpec) (boundRaw : Int) (maxDepth maxBoxes : Nat) : Bool :=
  let p := sp.toIv
  let b48I := fdivPos boundRaw 65536
  let p48 := Iv48Core.toPadIv48 p
  if p48.valid && -2305843009213693952 ≤ b48I && b48I ≤ 2305843009213693952 then
    let root48 : Iv48Core.Box3_48 := ⟨⟨0, Iv48Core.S48⟩, ⟨0, Iv48Core.S48⟩, ⟨0, Iv48Core.piHi48⟩⟩
    let res := Iv48Core.worklist3_48 (Iv48Core.padStepBox48 p48 (Int64.ofInt b48I)) maxBoxes [(maxDepth, root48)]
    if res == 0 then true
    else if res == 1 then false
    else autoCheckPadBudget64 p boundRaw maxDepth (min maxBoxes 1024)
  else autoCheckPadBudget64 p boundRaw maxDepth maxBoxes

@[noinline] def autoCheckPad (sp : PadSpec) (boundRaw : Int) (depth : Nat) : Bool :=
  let maxDepth := max depth 60
  let maxBoxes := max 8192 (1 <<< min depth 14)
  autoCheckPadBudget sp boundRaw maxDepth maxBoxes

/-! ### 1D & 2D Radial Chain / Three-Edge Cap Oracles -/

def evalRadialRhoIv (rIv tIv : FixedIv) : Option FixedIv :=
  let (st, ct) := FixedIv.sinCosIvFast tIv
  let rad := FixedIv.sub (FixedIv.sq rIv) (FixedIv.sq st)
  match FixedIv.sqrt rad with
  | none => none
  | some qIv => FixedIv.div (FixedIv.sub ct qIv) rIv

def evalRadialLogDerivIv (rIv tIv : FixedIv) : Option FixedIv :=
  let st := FixedIv.sin tIv
  let rad := FixedIv.sub (FixedIv.sq rIv) (FixedIv.sq st)
  match FixedIv.sqrt rad with
  | none => none
  | some qIv => FixedIv.div st qIv

def evalThreeEdgeHIv (rIv dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv rIv halfD with
  | none => none
  | some rhoIv =>
    let sd := FixedIv.sin dIv
    some (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq rhoIv) sd) 2)

def evalThreeEdgeHDerivIv (rIv dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv rIv halfD, evalRadialLogDerivIv rIv halfD with
  | some rhoIv, some bIv =>
    let (sd, cd) := FixedIv.sinCosIvFast dIv
    let factor := FixedIv.add cd (FixedIv.mul sd bIv)
    some (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq rhoIv) factor) 2)
  | _, _ => none

structure Radial1DSpec where
  r : Rat
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat
  c4 : Rat

structure Radial1DIv where
  r : FixedIv
  c0 : FixedIv
  c1 : FixedIv
  c2 : FixedIv
  c3 : FixedIv
  c4 : FixedIv

def Radial1DSpec.toIv (sp : Radial1DSpec) : Radial1DIv where
  r := FixedIv.ofRat sp.r
  c0 := FixedIv.ofRat sp.c0
  c1 := FixedIv.ofRat sp.c1
  c2 := FixedIv.ofRat sp.c2
  c3 := FixedIv.ofRat sp.c3
  c4 := FixedIv.ofRat sp.c4

def evalRadial1DIv (p : Radial1DIv) (dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv p.r halfD, evalThreeEdgeHIv p.r dIv with
  | some rhoIv, some hIv =>
    let v := FixedIv.add
      (FixedIv.add (FixedIv.add p.c0 (FixedIv.mul p.c1 dIv)) (FixedIv.mul p.c2 hIv))
      (FixedIv.quadRange p.c4 p.c3 rhoIv)
    some v
  | _, _ => none

def evalRadial1DDerivIv (p : Radial1DIv) (dIv : FixedIv) : Option FixedIv :=
  let halfD := FixedIv.divPosInt dIv 2
  match evalRadialRhoIv p.r halfD, evalRadialLogDerivIv p.r halfD, evalThreeEdgeHDerivIv p.r dIv with
  | some rhoIv, some bIv, some hdIv =>
    let drho := FixedIv.divPosInt (FixedIv.mul bIv rhoIv) 2
    let drho2 := FixedIv.mul bIv (FixedIv.sq rhoIv)
    some (FixedIv.add (FixedIv.add p.c1 (FixedIv.mul p.c2 hdIv))
      (FixedIv.add (FixedIv.mul p.c3 drho) (FixedIv.mul p.c4 drho2)))
  | _, _, _ => none

def radial1DLeafCheck (p : Radial1DIv) (boundRaw : Int) (seg : Box1) : Bool :=
  if seg.x.hi < seg.x.lo then true
  else
    match evalRadial1DIv p seg.x with
    | none => false
    | some nat =>
      if nat.hi ≤ boundRaw then true
      else
        match evalRadial1DDerivIv p seg.x with
        | none => false
        | some gx =>
          let ax := mvtAnchor seg.x gx
          let rx := mvtRem seg.x gx ax
          match evalRadial1DIv p (FixedIv.point ax) with
          | some va => va.hi + rx ≤ boundRaw
          | none => false

@[noinline] def checkRadial1DTree (sp : Radial1DSpec) (boundRaw : Int) (t : BoxTree 1) (dom : Box1) : Bool :=
  checkTree1 (radial1DLeafCheck sp.toIv boundRaw) t dom

@[noinline] def autoCheckRadial1D (sp : Radial1DSpec) (boundRaw : Int) (depth : Nat) (dom : Box1) : Bool :=
  autoCheck1 (radial1DLeafCheck sp.toIv boundRaw) depth dom

structure ThreeEdge2DSpec where
  r : Rat
  c0 : Rat
  a1 : Rat
  a2 : Rat
  b1 : Rat
  b2 : Rat
  g : Rat

structure ThreeEdge2DIv where
  r : FixedIv
  c0 : FixedIv
  a1 : FixedIv
  a2 : FixedIv
  b1 : FixedIv
  b2 : FixedIv
  g : FixedIv

def ThreeEdge2DSpec.toIv (sp : ThreeEdge2DSpec) : ThreeEdge2DIv where
  r := FixedIv.ofRat sp.r
  c0 := FixedIv.ofRat sp.c0
  a1 := FixedIv.ofRat sp.a1
  a2 := FixedIv.ofRat sp.a2
  b1 := FixedIv.ofRat sp.b1
  b2 := FixedIv.ofRat sp.b2
  g := FixedIv.ofRat sp.g

def evalThreeEdge2DIv (p : ThreeEdge2DIv) (d1Iv d2Iv : FixedIv) : Option FixedIv :=
  match evalThreeEdgeHIv p.r d1Iv, evalThreeEdgeHIv p.r d2Iv,
        evalThreeEdgeHIv p.r (FixedIv.add d1Iv d2Iv) with
  | some h1, some h2, some h12 =>
    some (FixedIv.add
      (FixedIv.add (FixedIv.add p.c0 (FixedIv.mul p.a1 d1Iv)) (FixedIv.mul p.a2 d2Iv))
      (FixedIv.add (FixedIv.add (FixedIv.mul p.b1 h1) (FixedIv.mul p.b2 h2)) (FixedIv.mul p.g h12)))
  | _, _, _ => none

def evalThreeEdge2DGradIv (p : ThreeEdge2DIv) (d1Iv d2Iv : FixedIv) :
    Option (FixedIv × FixedIv) :=
  match evalThreeEdgeHDerivIv p.r d1Iv, evalThreeEdgeHDerivIv p.r d2Iv,
        evalThreeEdgeHDerivIv p.r (FixedIv.add d1Iv d2Iv) with
  | some hd1, some hd2, some hd12 =>
    let g1 := FixedIv.add (FixedIv.add p.a1 (FixedIv.mul p.b1 hd1)) (FixedIv.mul p.g hd12)
    let g2 := FixedIv.add (FixedIv.add p.a2 (FixedIv.mul p.b2 hd2)) (FixedIv.mul p.g hd12)
    some (g1, g2)
  | _, _, _ => none

def threeEdge2DLeafCheck (p : ThreeEdge2DIv) (boundRaw : Int) (b : Box2) : Bool :=
  if b.x.hi < b.x.lo || b.y.hi < b.y.lo then true
  else
    match evalThreeEdge2DIv p b.x b.y with
    | none => false
    | some nat =>
      if nat.hi ≤ boundRaw then true
      else
        match evalThreeEdge2DGradIv p b.x b.y with
        | none => false
        | some (gx, gy) =>
          let ax := mvtAnchor b.x gx
          let ay := mvtAnchor b.y gy
          let rx := mvtRem b.x gx ax
          let ry := mvtRem b.y gy ay
          match evalThreeEdge2DIv p (FixedIv.point ax) (FixedIv.point ay) with
          | some va => va.hi + rx + ry ≤ boundRaw
          | none => false

@[noinline] def checkThreeEdge2DTree (sp : ThreeEdge2DSpec) (boundRaw : Int) (t : BoxTree 2) (dom : Box2) : Bool :=
  checkTree2 (threeEdge2DLeafCheck sp.toIv boundRaw) t dom

@[noinline] def autoCheckThreeEdge2D (sp : ThreeEdge2DSpec) (boundRaw : Int) (depth : Nat) (dom : Box2) : Bool :=
  autoCheck2 (threeEdge2DLeafCheck sp.toIv boundRaw) depth dom

/-! ### Decoded `Array Int` Batch Checkers (Accepting `SharedNative.CompactStream` Output) -/

def readBoxTreeAux (d : Nat) (data : Array Int) : Nat → Nat → Option (BoxTree d × Nat)
  | 0, _ => none
  | fuel + 1, pos =>
    match readNat data pos with
    | none => none
    | some (tag, p1) =>
      if tag == 0 then some (.leaf, p1)
      else
        let ax := tag - 1
        if h : ax < d then
          match readBoxTreeAux d data fuel p1 with
          | none => none
          | some (l, p2) =>
            match readBoxTreeAux d data fuel p2 with
            | none => none
            | some (r, p3) => some (.split ⟨ax, h⟩ l r, p3)
        else none

def decodeBoundarySpec (data : Array Int) (pos : Nat) : Option (BoundarySpec × Nat) := do
  let (qNum, p) ← readInt data pos
  let (qDen, p) ← readInt data p
  let (L, p) ← readRat data p
  let (pi, p) ← readRat data p
  let (pj, p) ← readRat data p
  let (lx, p) ← readRat data p
  let (le, p) ← readRat data p
  let (p1i, p) ← readRat data p
  let (p1j, p) ← readRat data p
  let (p2i, p) ← readRat data p
  let (p2j, p) ← readRat data p
  let (wi, p) ← readRat data p
  let (wj, p) ← readRat data p
  let (enforceLo, p) ← readBool data p
  let (cutMult, p) ← readNat data p
  let (lMaxSq, p) ← readRat data p
  some ({ qNum, qDen, L, pi, pj, lx, le, p1i, p1j, p2i, p2j, wi, wj, enforceLo, cutMult, lMaxSq }, p)

def decodeFaceSpec (data : Array Int) (pos : Nat) : Option (FaceSpec × Nat) := do
  let (p0, p) ← readRat data pos
  let (p1, p) ← readRat data p
  let (p2, p) ← readRat data p
  let (l0, p) ← readRat data p
  let (l1, p) ← readRat data p
  let (l2, p) ← readRat data p
  let (m0, p) ← readRat data p
  let (m1, p) ← readRat data p
  let (m2, p) ← readRat data p
  let (ordered, p) ← readBool data p
  some ({ p0, p1, p2, l0, l1, l2, m0, m1, m2, ordered }, p)

def decodePadSpec (data : Array Int) (pos : Nat) : Option (PadSpec × Nat) := do
  let (pP, p) ← readRat data pos
  let (pA, p) ← readRat data p
  let (pD, p) ← readRat data p
  let (lxAD, p) ← readRat data p
  let (leAD, p) ← readRat data p
  let (lxD, p) ← readRat data p
  let (leD, p) ← readRat data p
  let (lxA, p) ← readRat data p
  let (leA, p) ← readRat data p
  let (ccw, p) ← readBool data p
  some ({ pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA, ccw }, p)

def checkBoundaryBatchAux (data : Array Int) : Nat → Nat → Bool
  | 0, pos => pos == data.size
  | rem + 1, pos =>
    match decodeBoundarySpec data pos with
    | none => false
    | some (sp, p1) =>
      match readInt data p1 with
      | none => false
      | some (boundRaw, p2) =>
        match readNat data p2 with
        | none => false
        | some (mode, p3) =>
          if mode == 0 then
            match readNat data p3 with
            | none => false
            | some (depth, p4) =>
              if autoCheckBoundary sp boundRaw depth then checkBoundaryBatchAux data rem p4
              else false
          else if mode == 1 then
            match readBoxTreeAux 3 data (data.size - p3) p3 with
            | none => false
            | some (t, p4) =>
              if checkBoundaryTree sp boundRaw t then checkBoundaryBatchAux data rem p4
              else false
          else false

/-- Batch-verify a decoded `Array Int` of boundary oracle entries (`mode 0 = auto`, `1 = tree`). -/
@[noinline] def checkBoundaryBatchFromArray (data : Array Int) : Bool :=
  match readNat data 0 with
  | none => false
  | some (count, p1) => checkBoundaryBatchAux data count p1

def checkFaceBatchAux (data : Array Int) : Nat → Nat → Bool
  | 0, pos => pos == data.size
  | rem + 1, pos =>
    match decodeFaceSpec data pos with
    | none => false
    | some (sp, p1) =>
      match readInt data p1 with
      | none => false
      | some (boundRaw, p2) =>
        match readNat data p2 with
        | none => false
        | some (mode, p3) =>
          if mode == 0 then
            match readNat data p3 with
            | none => false
            | some (depth, p4) =>
              if autoCheckFace sp boundRaw depth then checkFaceBatchAux data rem p4
              else false
          else if mode == 1 then
            match readBoxTreeAux 2 data (data.size - p3) p3 with
            | none => false
            | some (t, p4) =>
              if checkFaceTree sp boundRaw t then checkFaceBatchAux data rem p4
              else false
          else false

/-- Batch-verify a decoded `Array Int` of face capacity oracle entries (`mode 0 = auto`, `1 = tree`). -/
@[noinline] def checkFaceBatchFromArray (data : Array Int) : Bool :=
  match readNat data 0 with
  | none => false
  | some (count, p1) => checkFaceBatchAux data count p1

def checkPadBatchAux (data : Array Int) : Nat → Nat → Bool
  | 0, pos => pos == data.size
  | rem + 1, pos =>
    match decodePadSpec data pos with
    | none => false
    | some (sp, p1) =>
      match readInt data p1 with
      | none => false
      | some (boundRaw, p2) =>
        match readNat data p2 with
        | none => false
        | some (mode, p3) =>
          if mode == 0 then
            match readNat data p3 with
            | none => false
            | some (depth, p4) =>
              if autoCheckPad sp boundRaw depth then checkPadBatchAux data rem p4
              else false
          else if mode == 1 then
            match readBoxTreeAux 3 data (data.size - p3) p3 with
            | none => false
            | some (t, p4) =>
              if checkPadTree sp boundRaw t then checkPadBatchAux data rem p4
              else false
          else false

/-- Batch-verify a decoded `Array Int` of pad triangle oracle entries (`mode 0 = auto`, `1 = tree`). -/
@[noinline] def checkPadBatchFromArray (data : Array Int) : Bool :=
  match readNat data 0 with
  | none => false
  | some (count, p1) => checkPadBatchAux data count p1


/-! ### Exact `S = 2^64` Fallback Bisection & Online Upper-Bound Entrypoints -/

def bisectBoundAux (chk : Int → Bool) (lo hi tol : Int) : Nat → Option Int
  | 0 => if chk hi then some hi else none
  | fuel + 1 =>
    if hi - lo ≤ tol then some hi
    else
      let mid := fdivPos (lo + hi) 2
      if chk mid then bisectBoundAux chk lo mid tol fuel
      else bisectBoundAux chk mid hi tol fuel

def expandHiAux (chk : Int → Bool) (cur step : Int) : Nat → Option (Int × Int)
  | 0 => none
  | fuel + 1 =>
    let hi := cur + step
    if chk hi then some (cur, hi)
    else expandHiAux chk hi (step * 2) fuel

/-- Pure-`Init` online face capacity upper bound at exact `S = 2^64`.
Proves `∀ t ∈ Δ, H_f(t) ≤ ubRaw / 2^64`. -/
@[noinline] def evalFaceUpperOnline (sp : FaceSpec) (tolRaw : Int) : Option (Int × Bool) :=
  let p := sp.toIv
  let tol48I := max 1 (fdivPos tolRaw 65536)
  let p48 := Iv48Core.toFaceIv48 p
  let res48 : Option Int64 :=
    if p48.valid && tol48I ≤ 2305843009213693952 then
      let t48 := Int64.ofInt tol48I
      match Iv48Core.solveFaceUpper48 p48 t48 52 16384 with
      | some v => some v
      | none =>
        match Iv48Core.solveFaceUpper48 p48 t48 60 65536 with
        | some v => some v
        | none => Iv48Core.solveFaceBisect48 p48 t48
    else none
  match res48 with
  | some b48 => some (b48.toInt * 65536, false)
  | none =>
    let chk := fun b => autoCheckFaceBudget64 p b 32 8192
    let lo0 := p.cMaxHi
    if chk lo0 then some (lo0, true)
    else
      match expandHiAux chk lo0 (max tolRaw (S / 1000)) 32 with
      | some (lo, hi) => (bisectBoundAux chk lo hi (max 1 tolRaw) 40).map (·, true)
      | none => none

/-- Pure-`Init` online boundary edge upper bound at exact `S = 2^64`.
Proves `∀ (x_i, x_j, δ), F(x_i, x_j, δ) ≤ ubRaw / 2^64`. -/
@[noinline] def evalBoundaryUpperOnline (sp : BoundarySpec) (tolRaw : Int) : Option (Int × Bool) :=
  match sp.toIv with
  | none => none
  | some p =>
    let tol48I := max 1 (fdivPos tolRaw 65536)
    let c2Ok :=
      match n30Corner2AlphaIv sp with
      | some _ => sp.cutMult == 0
      | none => false
    let p48 := Iv48Core.toBoundaryIv48 p c2Ok
    let res48 : Option Int64 :=
      if p48.valid && tol48I ≤ 2305843009213693952 then
        let t48 := Int64.ofInt tol48I
        match Iv48Core.solveBoundaryUpper48 sp p p48 t48 60 32768 with
        | some v => some v
        | none => Iv48Core.solveBoundaryBisect48 sp p p48 t48
      else none
    match res48 with
    | some b48 => some (b48.toInt * 65536, false)
    | none =>
      let chk := fun b => checkBoundaryDiag sp p b && autoCheckBoundaryBudget64 p b 40 8192
      let lo0 :=
        match n30Corner2AlphaIv sp with
        | some civ => civ.hi
        | none => p.negMinPPi.hi
      if chk lo0 then some (lo0, true)
      else
        match expandHiAux chk lo0 (max tolRaw (S / 1000)) 32 with
        | some (lo, hi) => (bisectBoundAux chk lo hi (max 1 tolRaw) 40).map (·, true)
        | none => none

/-! ### Pure-`Init` Open-Addressing Hash Map (`K2HashMap`, zero `partial`, zero `Std`) -/

@[inline] def mix64 (x : UInt64) : UInt64 :=
  let x1 := (x ^^^ (x >>> (30 : UInt64))) * (0xbf58476d1ce4e5b9 : UInt64)
  let x2 := (x1 ^^^ (x1 >>> (27 : UInt64))) * (0x94d049bb133111eb : UInt64)
  x2 ^^^ (x2 >>> (31 : UInt64))

@[inline] def hashInt64Mix (h : UInt64) (z : Int) : UInt64 :=
  let tag : UInt64 := if 0 ≤ z then 0 else 1
  let mag : UInt64 := z.natAbs.toUInt64
  mix64 (h ^^^ (tag * 0x9e3779b97f4a7c15) ^^^ mag)

@[inline] def hashRatMix (h : UInt64) (q : Rat) : UInt64 :=
  hashInt64Mix (hashInt64Mix h q.num) (Int.ofNat q.den)

class K2Key (α : Type) where
  hashK : α → UInt64
  beqK : α → α → Bool

structure K2Map (α β : Type) where
  buckets : Array (Option (α × β))
  size : Nat
  deriving Inhabited

def K2Map.empty {α β : Type} (cap : Nat := 1024) : K2Map α β :=
  let c := if cap < 16 then 16 else cap
  ⟨Array.replicate c none, 0⟩

def K2Map.findAux {α β : Type} [K2Key α] (bkts : Array (Option (α × β))) (k : α) :
    Nat → Nat → Option β
  | 0, _ => none
  | rem + 1, idx =>
    match bkts.getD idx none with
    | none => none
    | some (k', v) =>
      if K2Key.beqK k' k then some v
      else
        let nxt := if idx + 1 == bkts.size then 0 else idx + 1
        K2Map.findAux bkts k rem nxt

def K2Map.find? {α β : Type} [K2Key α] (m : K2Map α β) (k : α) : Option β :=
  if m.buckets.size == 0 then none
  else
    let idx := (K2Key.hashK k % m.buckets.size.toUInt64).toNat
    K2Map.findAux m.buckets k m.buckets.size idx

def K2Map.putRawAux {α β : Type} [K2Key α] (bkts : Array (Option (α × β))) (k : α) (v : β) :
    Nat → Nat → Array (Option (α × β)) × Bool
  | 0, _ => (bkts, false)
  | rem + 1, idx =>
    match bkts.getD idx none with
    | none => (bkts.set! idx (some (k, v)), true)
    | some (k', _) =>
      if K2Key.beqK k' k then (bkts.set! idx (some (k, v)), false)
      else
        let nxt := if idx + 1 == bkts.size then 0 else idx + 1
        K2Map.putRawAux bkts k v rem nxt

def K2Map.rehash {α β : Type} [K2Key α] (m : K2Map α β) (newCap : Nat) : K2Map α β :=
  let b0 : Array (Option (α × β)) := Array.replicate newCap none
  let (b1, sz) := m.buckets.foldl (fun (acc, cnt) ent =>
    match ent with
    | none => (acc, cnt)
    | some (k, v) =>
      let idx := (K2Key.hashK k % newCap.toUInt64).toNat
      let (acc', added) := K2Map.putRawAux acc k v newCap idx
      (acc', if added then cnt + 1 else cnt)) (b0, 0)
  ⟨b1, sz⟩

def K2Map.insert {α β : Type} [K2Key α] (m : K2Map α β) (k : α) (v : β) : K2Map α β :=
  let m' := if m.size * 2 + 1 ≥ m.buckets.size then m.rehash (max 32 (m.buckets.size * 2)) else m
  let cap := m'.buckets.size
  let idx := (K2Key.hashK k % cap.toUInt64).toNat
  let (b', added) := K2Map.putRawAux m'.buckets k v cap idx
  ⟨b', if added then m'.size + 1 else m'.size⟩

instance : K2Key Nat where
  hashK n := mix64 (n.toUInt64 ^^^ 0x9e3779b97f4a7c15)
  beqK a b := a == b

instance : K2Key (Array Int) where
  hashK a := a.foldl hashInt64Mix 14695981039346656037
  beqK a b := a.size == b.size && allIdx a.size fun i => a.getD i 0 == b.getD i 0

structure FaceKey where
  den : Int
  p0 : Int
  l0 : Int
  m0 : Int
  p1 : Int
  l1 : Int
  m1 : Int
  p2 : Int
  l2 : Int
  m2 : Int
  deriving Inhabited

instance : K2Key FaceKey where
  hashK k :=
    let h := hashInt64Mix 14695981039346656037 k.den
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p0) k.l0) k.m0
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p1) k.l1) k.m1
    hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p2) k.l2) k.m2
  beqK a b :=
    a.den == b.den && a.p0 == b.p0 && a.l0 == b.l0 && a.m0 == b.m0 &&
    a.p1 == b.p1 && a.l1 == b.l1 && a.m1 == b.m1 &&
    a.p2 == b.p2 && a.l2 == b.l2 && a.m2 == b.m2

structure BndKeyInt where
  den : Int
  L : Int
  pi : Int
  pj : Int
  lx : Int
  le : Int
  p1i : Int
  p1j : Int
  p2i : Int
  p2j : Int
  wi : Int
  wj : Int
  isCut : Bool
  deriving Inhabited

instance : K2Key BndKeyInt where
  hashK k :=
    let h := hashInt64Mix 14695981039346656037 k.den
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.L) k.pi) k.pj
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.lx) k.le) k.p1i
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h k.p1j) k.p2i) k.p2j
    let h := hashInt64Mix (hashInt64Mix h k.wi) k.wj
    mix64 (h ^^^ (if k.isCut then 1 else 0))
  beqK a b :=
    a.den == b.den && a.isCut == b.isCut && a.L == b.L && a.pi == b.pi && a.pj == b.pj &&
    a.lx == b.lx && a.le == b.le && a.p1i == b.p1i && a.p1j == b.p1j &&
    a.p2i == b.p2i && a.p2j == b.p2j && a.wi == b.wi && a.wj == b.wj

structure BndKeyRat where
  L : Rat
  pi : Rat
  pj : Rat
  lx : Rat
  le : Rat
  p1i : Rat
  p1j : Rat
  p2i : Rat
  p2j : Rat
  isCut : Bool
  deriving Inhabited

instance : K2Key BndKeyRat where
  hashK k :=
    let h := hashRatMix 14695981039346656037 k.L
    let h := hashRatMix (hashRatMix (hashRatMix h k.pi) k.pj) k.lx
    let h := hashRatMix (hashRatMix (hashRatMix h k.le) k.p1i) k.p1j
    let h := hashRatMix (hashRatMix h k.p2i) k.p2j
    mix64 (h ^^^ (if k.isCut then 1 else 0))
  beqK a b :=
    a.isCut == b.isCut &&
    a.L.num == b.L.num && a.L.den == b.L.den &&
    a.pi.num == b.pi.num && a.pi.den == b.pi.den &&
    a.pj.num == b.pj.num && a.pj.den == b.pj.den &&
    a.lx.num == b.lx.num && a.lx.den == b.lx.den &&
    a.le.num == b.le.num && a.le.den == b.le.den &&
    a.p1i.num == b.p1i.num && a.p1i.den == b.p1i.den &&
    a.p1j.num == b.p1j.num && a.p1j.den == b.p1j.den &&
    a.p2i.num == b.p2i.num && a.p2i.den == b.p2i.den &&
    a.p2j.num == b.p2j.num && a.p2j.den == b.p2j.den

structure K2Stats where
  faceTot : Nat := 0
  faceMiss : Nat := 0
  ordTot : Nat := 0
  ordMiss : Nat := 0
  adjTot : Nat := 0
  adjMiss : Nat := 0
  cutTot : Nat := 0
  cutMiss : Nat := 0
  s64Fallbacks : Nat := 0
  deriving Inhabited

structure K2Memo where
  faces : K2Map FaceKey Int
  bndsInt : K2Map BndKeyInt Int
  bndsRat : K2Map BndKeyRat Int
  stats : K2Stats
  deriving Inhabited

def K2Memo.empty (fCap : Nat := 4096) (bCap : Nat := 2048) : K2Memo :=
  ⟨K2Map.empty fCap, K2Map.empty bCap, K2Map.empty bCap, {}⟩

@[inline] def faceSpecOfKey (k : FaceKey) : FaceSpec :=
  let d := k.den.toNat
  { p0 := mkRat k.p0 d, p1 := mkRat k.p1 d, p2 := mkRat k.p2 d
    l0 := mkRat k.l0 d, l1 := mkRat k.l1 d, l2 := mkRat k.l2 d
    m0 := mkRat k.m0 d, m1 := mkRat k.m1 d, m2 := mkRat k.m2 d
    ordered := false }

@[inline] def bndSpecOfIntKey (uNum uDen : Int) (k : BndKeyInt) : BoundarySpec :=
  let d := k.den.toNat
  { qNum := uDen, qDen := uNum
    L := mkRat k.L d, pi := mkRat k.pi d, pj := mkRat k.pj d
    lx := mkRat k.lx d, le := mkRat k.le d
    p1i := mkRat k.p1i d, p1j := mkRat k.p1j d
    p2i := mkRat k.p2i d, p2j := mkRat k.p2j d
    wi := mkRat k.wi d, wj := mkRat k.wj d
    enforceLo := !k.isCut
    cutMult := if k.isCut then 2 else 0
    lMaxSq := mkRat 4 1 }

@[inline] def bndSpecOfRatKey (uNum uDen : Int) (k : BndKeyRat) : BoundarySpec :=
  { qNum := uDen, qDen := uNum
    L := k.L, pi := k.pi, pj := k.pj, lx := k.lx, le := k.le
    p1i := k.p1i, p1j := k.p1j, p2i := k.p2i, p2j := k.p2j
    wi := mkRat 0 1, wj := mkRat 0 1
    enforceLo := !k.isCut
    cutMult := if k.isCut then 2 else 0
    lMaxSq := mkRat 4 1 }

def K2Memo.getOrEvalFace (memo : K2Memo) (k : FaceKey) (tolRaw : Int) : Option (Int × K2Memo) :=
  let st0 := { memo.stats with faceTot := memo.stats.faceTot + 1 }
  match memo.faces.find? k with
  | some v => some (v, { memo with stats := st0 })
  | none =>
    match evalFaceUpperOnline (faceSpecOfKey k) tolRaw with
    | none => none
    | some (v, fb) =>
      let st1 := { st0 with faceMiss := st0.faceMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
      some (v, { memo with faces := memo.faces.insert k v, stats := st1 })

def K2Memo.getOrEvalBndInt (memo : K2Memo) (uNum uDen : Int) (k : BndKeyInt)
    (tolOrd tolCut : Int) : Option (Int × K2Memo) :=
  let isAdj := !k.isCut && (k.wi != 0 || k.wj != 0)
  let st0 :=
    if k.isCut then { memo.stats with cutTot := memo.stats.cutTot + 1 }
    else if isAdj then { memo.stats with adjTot := memo.stats.adjTot + 1 }
    else { memo.stats with ordTot := memo.stats.ordTot + 1 }
  match memo.bndsInt.find? k with
  | some v => some (v, { memo with stats := st0 })
  | none =>
    let tol := if k.isCut || isAdj then tolCut else tolOrd
    match evalBoundaryUpperOnline (bndSpecOfIntKey uNum uDen k) tol with
    | none => none
    | some (v, fb) =>
      let st1 :=
        if k.isCut then { st0 with cutMiss := st0.cutMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
        else if isAdj then { st0 with adjMiss := st0.adjMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
        else { st0 with ordMiss := st0.ordMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
      some (v, { memo with bndsInt := memo.bndsInt.insert k v, stats := st1 })

def K2Memo.getOrEvalBndRat (memo : K2Memo) (uNum uDen : Int) (k : BndKeyRat)
    (tolOrd tolCut : Int) : Option (Int × K2Memo) :=
  let st0 :=
    if k.isCut then { memo.stats with cutTot := memo.stats.cutTot + 1 }
    else { memo.stats with ordTot := memo.stats.ordTot + 1 }
  match memo.bndsRat.find? k with
  | some v => some (v, { memo with stats := st0 })
  | none =>
    let tol := if k.isCut then tolCut else tolOrd
    match evalBoundaryUpperOnline (bndSpecOfRatKey uNum uDen k) tol with
    | none => none
    | some (v, fb) =>
      let st1 :=
        if k.isCut then { st0 with cutMiss := st0.cutMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
        else { st0 with ordMiss := st0.ordMiss + 1, s64Fallbacks := st0.s64Fallbacks + (if fb then 1 else 0) }
      some (v, { memo with bndsRat := memo.bndsRat.insert k v, stats := st1 })

end VoronoiK2


/-! ## Section 2: `VoronoiD1` — `d = 1` Radial-Slab Ring Verifier (`OneDeepRing`) -/

namespace VoronoiD1

open IntStream
open VoronoiK2

structure RadialSlab where
  lo : Int
  hi : Int
  deriving Inhabited

def checkSlabChain (curHi sHi : Int) : List RadialSlab → Bool
  | [] => sHi ≤ curHi
  | sl :: rest => sl.lo ≤ sl.hi && sl.lo ≤ curHi && checkSlabChain sl.hi sHi rest

def checkSlabPartition (sLo sHi : Int) : List RadialSlab → Bool
  | [] => false
  | sl :: rest => sl.lo ≤ sl.hi && sl.lo ≤ sLo && checkSlabChain sl.hi sHi rest

def checkRoleCutsAux (qNum qDen prevNum prevDen : Int) : List (Int × Int) → Bool
  | [] => true
  | (cn, cd) :: rest =>
    0 < cd &&
    prevNum * cd < cn * prevDen &&
    (qNum - qDen) * cd < cn * qDen &&
    cn * cn * qDen * qDen < (qNum * qNum - qDen * qDen) * cd * cd &&
    checkRoleCutsAux qNum qDen cn cd rest

def checkRoleCuts (qNum qDen : Int) : List (Int × Int) → Bool
  | [] => true
  | (cn, cd) :: rest =>
    0 < qDen && qDen < qNum &&
    0 < cd &&
    (qNum - qDen) * cd < cn * qDen &&
    cn * cn * qDen * qDen < (qNum * qNum - qDen * qDen) * cd * cd &&
    checkRoleCutsAux qNum qDen cn cd rest

inductive GTMode where
  | all
  | tle2
  | tge3
  deriving DecidableEq, Inhabited

inductive C2Mode where
  | all
  | m00
  | m0p
  | mp0
  | mpp
  deriving DecidableEq, Inhabited

inductive R0Mode where
  | all
  | eq2
  | ge3
  deriving DecidableEq, Inhabited

inductive C2Side where
  | all
  | side2L
  | side2R
  deriving DecidableEq, Inhabited

structure D1Transition where
  faceTerms : Array (Nat × Nat)
  bndTerms : Array (Nat × Nat)
  dualTerms : Array (Int × Int)
  piTerms : Array (Int × Int)
  piAngleTerms : Array (Int × Int)
  nEq : Nat
  deriving Inhabited

structure D1RingLeafCert where
  nTarget : Nat
  B : Nat
  k : Nat
  h : Nat
  hasZeroFan : Bool
  gTMode : GTMode
  c2Mode : C2Mode
  r0Mode : R0Mode
  c2Side : C2Side
  slab : RadialSlab
  den : Int
  denPi : Int
  L : Int
  pZ : Int
  mu1 : Int
  mu2 : Int
  mu0 : Int
  muM : Int
  muT3 : Int
  muR0 : Int
  hCyc : Int
  muB : Int
  faceBounds : Array Int
  bndBounds : Array Int
  transitions : Array D1Transition
  deriving Inhabited

def sumIndexedBoundsAux (bounds : Array Int) (terms : Array (Nat × Nat)) (i : Nat) (acc : Int) :
    Option Int :=
  if h : i < terms.size then
    let (idx, mult) := terms[i]
    if mult == 0 || bounds.size ≤ idx then none
    else sumIndexedBoundsAux bounds terms (i + 1) (acc + Int.ofNat mult * bounds.getD idx 0)
  else some acc
termination_by terms.size - i

@[inline] def sumIndexedBounds (bounds : Array Int) (terms : Array (Nat × Nat)) : Option Int :=
  sumIndexedBoundsAux bounds terms 0 0

def sumScaledFracsAux (den : Int) (terms : Array (Int × Int)) (i : Nat) (acc : FixedIv) : FixedIv :=
  if h : i < terms.size then
    let (cf, num) := terms[i]
    let term := FixedIv.scaleInt cf (FixedIv.ofFrac num den)
    sumScaledFracsAux den terms (i + 1) (FixedIv.add acc term)
  else acc
termination_by terms.size - i

@[inline] def sumScaledFracs (den : Int) (terms : Array (Int × Int)) : FixedIv :=
  sumScaledFracsAux den terms 0 FixedIv.zero

def sumScaledPiFracsAux (den : Int) (terms : Array (Int × Int)) (i : Nat) (acc : FixedIv) : FixedIv :=
  if h : i < terms.size then
    let (cf, num) := terms[i]
    let term := FixedIv.scaleInt cf (FixedIv.mul FixedIv.pi (FixedIv.ofFrac num den))
    sumScaledPiFracsAux den terms (i + 1) (FixedIv.add acc term)
  else acc
termination_by terms.size - i

@[inline] def sumScaledPiFracs (den : Int) (terms : Array (Int × Int)) : FixedIv :=
  sumScaledPiFracsAux den terms 0 FixedIv.zero

def eqmFactorIv (qNum qDen muM den : Int) : FixedIv :=
  let qIv := FixedIv.ofFrac qNum qDen
  let s0Iv := FixedIv.sub (FixedIv.ofInt 7) qIv
  let bracket := FixedIv.sub FixedIv.one (FixedIv.divPosInt (FixedIv.sq s0Iv) 4)
  FixedIv.mul (FixedIv.ofFrac muM den) bracket

def checkD1Transition (qNum qDen : Int) (cert : D1RingLeafCert) (tr : D1Transition) : Bool :=
  match sumIndexedBounds cert.faceBounds tr.faceTerms,
        sumIndexedBounds cert.bndBounds tr.bndTerms with
  | some fHi, some bHi =>
    let dualIv := sumScaledFracs cert.den tr.dualTerms
    let piIv := sumScaledFracs cert.denPi tr.piTerms
    let angIv := sumScaledPiFracs cert.den tr.piAngleTerms
    let eqmIv :=
      if tr.nEq == 0 then FixedIv.zero
      else FixedIv.scaleInt (Int.ofNat tr.nEq) (eqmFactorIv qNum qDen cert.muM cert.den)
    let linIv := FixedIv.add (FixedIv.add (FixedIv.add dualIv piIv) angIv) eqmIv
    fHi + bHi + linIv.hi ≤ 0
  | _, _ => false

def r0ModeCoeff : R0Mode → Int
  | .all => 0
  | .eq2 => 1
  | .ge3 => 2

def evalD1ObjectiveIv (cert : D1RingLeafCert) (c1 c2 : Nat) : FixedIv :=
  let tH := FixedIv.scaleInt (Int.ofNat cert.k) (FixedIv.ofFrac cert.hCyc cert.denPi)
  let tB := FixedIv.scaleInt (Int.ofNat cert.B) (FixedIv.ofFrac cert.muB cert.denPi)
  let t1 := FixedIv.scaleInt (Int.ofNat c1) (FixedIv.ofFrac cert.mu1 cert.den)
  let t2 := FixedIv.scaleInt (Int.ofNat c2) (FixedIv.ofFrac cert.mu2 cert.den)
  let t0 := if cert.hasZeroFan then FixedIv.ofFrac cert.mu0 cert.den else FixedIv.zero
  let tT3 := if cert.gTMode == .tge3 then FixedIv.ofFrac cert.muT3 cert.den else FixedIv.zero
  let tR0 := FixedIv.scaleInt (r0ModeCoeff cert.r0Mode) (FixedIv.ofFrac cert.muR0 cert.den)
  let tAng := FixedIv.scaleInt 2
    (FixedIv.mul FixedIv.pi
      (FixedIv.add (FixedIv.ofFrac cert.L cert.den) (FixedIv.ofFrac cert.pZ cert.den)))
  FixedIv.sub
    (FixedIv.sub
      (FixedIv.sub
        (FixedIv.sub (FixedIv.add (FixedIv.add (FixedIv.add tH tB) t1) t2) t0)
        tT3)
      tR0)
    tAng

@[noinline] def checkD1RingLeaf (qNum qDen : Int) (cert : D1RingLeafCert) : Bool :=
  0 < qDen && 4 * qDen < qNum &&
  0 < cert.den && 0 < cert.denPi &&
  1 ≤ cert.B && 1 ≤ cert.k &&
  cert.slab.lo ≤ cert.slab.hi &&
  cert.B + cert.k + 1 ≤ cert.nTarget &&
  let so := cert.nTarget - 1 - cert.B - cert.k
  cert.h ≤ so && so ≤ 2 * cert.h && cert.h ≤ cert.k &&
  let c1 := 2 * cert.h - so
  let c2 := so - cert.h
  (cert.gTMode == .all || 0 < c1) &&
  (cert.c2Mode == .all || c2 == 1) &&
  (cert.c2Side == .all || c2 == 1) &&
  (cert.r0Mode == .all || (cert.c2Mode == .m00 && cert.hasZeroFan && 3 ≤ cert.k && c2 == 1)) &&
  0 ≤ cert.L && 0 ≤ cert.muM &&
  (if cert.hasZeroFan then 0 ≤ cert.mu0 else cert.mu0 == 0) &&
  (if cert.gTMode == .tge3 then 0 ≤ cert.muT3 else cert.muT3 == 0) &&
  (match cert.r0Mode with
   | .all => cert.muR0 == 0
   | .eq2 => true
   | .ge3 => 0 ≤ cert.muR0) &&
  allArray cert.transitions (checkD1Transition qNum qDen cert) &&
  (evalD1ObjectiveIv cert c1 c2).hi < 0

@[noinline] def checkD1SlabPartition (qNum qDen sLo sHi : Int) (leaves : List D1RingLeafCert) : Bool :=
  checkSlabPartition sLo sHi (leaves.map fun c => c.slab) &&
  leaves.all (checkD1RingLeaf qNum qDen)

/-! ### Decoded `Array Int` Parser for `d = 1` Slab Partitions -/

def decodeGTMode (data : Array Int) (pos : Nat) : Option (GTMode × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.tle2, p)
  | some (2, p) => some (.tge3, p)
  | _ => none

def decodeC2Mode (data : Array Int) (pos : Nat) : Option (C2Mode × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.m00, p)
  | some (2, p) => some (.m0p, p)
  | some (3, p) => some (.mp0, p)
  | some (4, p) => some (.mpp, p)
  | _ => none

def decodeR0Mode (data : Array Int) (pos : Nat) : Option (R0Mode × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.eq2, p)
  | some (2, p) => some (.ge3, p)
  | _ => none

def decodeC2Side (data : Array Int) (pos : Nat) : Option (C2Side × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.side2L, p)
  | some (2, p) => some (.side2R, p)
  | _ => none

def decodeD1Transition (data : Array Int) (pos : Nat) : Option (D1Transition × Nat) := do
  let (faceTerms, p) ← readArray readNatPair data pos
  let (bndTerms, p) ← readArray readNatPair data p
  let (dualTerms, p) ← readArray readIntPair data p
  let (piTerms, p) ← readArray readIntPair data p
  let (piAngleTerms, p) ← readArray readIntPair data p
  let (nEq, p) ← readNat data p
  some ({ faceTerms, bndTerms, dualTerms, piTerms, piAngleTerms, nEq }, p)

def decodeD1RingLeafCert (data : Array Int) (pos : Nat) : Option (D1RingLeafCert × Nat) := do
  let (nTarget, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (k, p) ← readNat data p
  let (h, p) ← readNat data p
  let (hasZeroFan, p) ← readBool data p
  let (gTMode, p) ← decodeGTMode data p
  let (c2Mode, p) ← decodeC2Mode data p
  let (r0Mode, p) ← decodeR0Mode data p
  let (c2Side, p) ← decodeC2Side data p
  let (slabLo, p) ← readInt data p
  let (slabHi, p) ← readInt data p
  let (den, p) ← readInt data p
  let (denPi, p) ← readInt data p
  let (L, p) ← readInt data p
  let (pZ, p) ← readInt data p
  let (mu1, p) ← readInt data p
  let (mu2, p) ← readInt data p
  let (mu0, p) ← readInt data p
  let (muM, p) ← readInt data p
  let (muT3, p) ← readInt data p
  let (muR0, p) ← readInt data p
  let (hCyc, p) ← readInt data p
  let (muB, p) ← readInt data p
  let (faceBounds, p) ← readIntArray data p
  let (bndBounds, p) ← readIntArray data p
  let (transitions, p) ← readArray decodeD1Transition data p
  some ({
    nTarget, B, k, h, hasZeroFan, gTMode, c2Mode, r0Mode, c2Side,
    slab := ⟨slabLo, slabHi⟩,
    den, denPi, L, pZ, mu1, mu2, mu0, muM, muT3, muR0, hCyc, muB,
    faceBounds, bndBounds, transitions
  }, p)

def decodeD1SlabPartition (data : Array Int) : Option (List D1RingLeafCert) :=
  match readList decodeD1RingLeafCert data 0 with
  | none => none
  | some (leaves, pos) => if pos == data.size then some leaves else none

/-- Direct decoded-`Array Int` checker for a `d = 1` radial-slab partition. -/
@[noinline] def checkD1SlabPartitionFromArray (qNum qDen sLo sHi : Int) (data : Array Int) : Bool :=
  match decodeD1SlabPartition data with
  | none => false
  | some leaves => checkD1SlabPartition qNum qDen sLo sHi leaves

/-- Check a decoded list of independent `d = 1` ring leaf certificates (no `.bin` side-channel). -/
def decodeD1RingLeaves (data : Array Int) : Option (List D1RingLeafCert) :=
  match readList decodeD1RingLeafCert data 0 with
  | none => none
  | some (leaves, pos) => if pos == data.size then some leaves else none

@[noinline] def checkD1RingLeavesFromArray (qNum qDen : Int) (data : Array Int) : Bool :=
  match decodeD1RingLeaves data with
  | none => false
  | some leaves => !leaves.isEmpty && leaves.all (checkD1RingLeaf qNum qDen)

end VoronoiD1

/-! ## Section 3: `VoronoiK4` — Pure `O(E)` Serialized-Potential Flow-Duality Verifier (`FlowDuality`) -/

namespace VoronoiK4

open IntStream
open VoronoiK2

inductive K4Kind where
  | v4f
  | v5Excl
  | v4fCm4
  deriving DecidableEq, Inhabited

structure IntCoreTuple where
  graphId : Nat
  degs : Array Nat
  branches : Array Nat
  dddFaces : Nat
  deriving DecidableEq, Inhabited

@[inline] def n23Bounds (t b : Nat) : Nat × Nat × Nat × Nat :=
  (t - b, t - 1, t - 2 * b, t - 2)

@[inline] def evalN23Term (mu2Lo mu2Hi mu3Lo mu3Hi : Int) (t b : Nat) : Int :=
  let (l2, u2, l3, u3) := n23Bounds t b
  mu2Hi * Int.ofNat u2 - mu2Lo * Int.ofNat l2 + mu3Hi * Int.ofNat u3 - mu3Lo * Int.ofNat l3

@[inline] def matGet (M : Array (Array Int)) (i j : Nat) (defaultVal : Int) : Int :=
  (M.getD i #[]).getD j defaultVal

@[inline] def isSquareMat (n : Nat) (M : Array (Array Int)) : Bool :=
  M.size == n && allArray M (fun row => row.size == n)

structure K4PsiBlock where
  nT : Nat
  halfNeg : Int
  firstEdges : Array (Nat × Nat × Int)
  midEdges : Array (Nat × Nat × Int)
  lastEdges : Array (Nat × Nat × Int)
  matM : Array (Array Int)
  matFM : Array (Array Int)
  matD : Array (Array Int)
  deriving Inhabited

/-- Pure `O(nT * |E_psi|)` zero-Floyd-Warshall verification of a `Psi` block
(exact mirror of `FlowDuality.checkK4PsiBlock`). -/
@[noinline] def checkK4PsiBlock (blk : K4PsiBlock) : Bool :=
  blk.halfNeg < 0 &&
  isSquareMat blk.nT blk.matM &&
  isSquareMat blk.nT blk.matFM &&
  isSquareMat blk.nT blk.matD &&
  allIdx blk.nT (fun i => matGet blk.matM i i blk.halfNeg == 0) &&
  allArray blk.midEdges (fun (u, v, w) =>
    u < blk.nT && v < blk.nT &&
    allIdx blk.nT fun i =>
      let miu := matGet blk.matM i u blk.halfNeg
      if blk.halfNeg < miu then
        let miv := matGet blk.matM i v blk.halfNeg
        blk.halfNeg < miv && miu + w ≤ miv
      else true) &&
  allArray blk.firstEdges (fun (a, u, w) =>
    a < blk.nT && u < blk.nT &&
    allIdx blk.nT fun v =>
      let muv := matGet blk.matM u v blk.halfNeg
      if blk.halfNeg < muv then
        let fav := matGet blk.matFM a v blk.halfNeg
        blk.halfNeg < fav && w + muv ≤ fav
      else true) &&
  allArray blk.lastEdges (fun (v, b, w) =>
    v < blk.nT && b < blk.nT &&
    allIdx blk.nT fun a =>
      let fav := matGet blk.matFM a v blk.halfNeg
      if blk.halfNeg < fav then
        let dab := matGet blk.matD a b blk.halfNeg
        blk.halfNeg < dab && fav + w ≤ dab
      else true)

structure K4FactoredC6Cert where
  nStates : Nat
  halfNeg : Int
  initWeights : Array (Nat × Int)
  stepLayers : Array (Array (Nat × Nat × Int))
  layerTables : Array (Array Int)
  outMax : Int
  deriving Inhabited

/-- Pure `O(E_c6)` zero-DP check of a factored `C6` cap witness
(exact mirror of `FlowDuality.checkK4FactoredC6`). -/
@[noinline] def checkK4FactoredC6 (fc : K4FactoredC6Cert) : Bool :=
  fc.halfNeg < 0 &&
  if fc.stepLayers.isEmpty && fc.layerTables.isEmpty then
    0 ≤ fc.outMax
  else
    fc.layerTables.size == fc.stepLayers.size + 1 &&
    allArray fc.layerTables (fun tbl => tbl.size == fc.nStates) &&
    (let l0 := fc.layerTables.getD 0 #[]
     allArray fc.initWeights fun (s, w) =>
       s < fc.nStates &&
       (if fc.halfNeg < w then
         let lv := l0.getD s fc.halfNeg
         fc.halfNeg < lv && w ≤ lv
        else true)) &&
    allIdx fc.stepLayers.size (fun t =>
      let prev := fc.layerTables.getD t #[]
      let cur := fc.layerTables.getD (t + 1) #[]
      allArray (fc.stepLayers.getD t #[]) fun (u, v, w) =>
        u < fc.nStates && v < fc.nStates &&
        (let pv := prev.getD u fc.halfNeg
         if fc.halfNeg < pv && fc.halfNeg < w then
           let cv := cur.getD v fc.halfNeg
           fc.halfNeg < cv && pv + w ≤ cv
         else true)) &&
    (let lastTbl := fc.layerTables.getD (fc.layerTables.size - 1) #[]
     allIdx fc.nStates fun s =>
       let lv := lastTbl.getD s fc.halfNeg
       if fc.halfNeg < lv then lv ≤ fc.outMax else true)

structure K4CondB where
  t0 : Nat
  t1 : Nat
  t2 : Nat
  faceIdx : Nat
  deriving Inhabited

structure K4CondC where
  tauIdx : Nat
  tVal : Nat
  bVal : Nat
  rVal : Nat
  deriving Inhabited

structure K4DeepSpec where
  tauIdx : Nat
  tVal : Nat
  bVal : Nat
  deriving Inhabited

structure K4IntCoreRow where
  fVal : Nat
  tuple : IntCoreTuple
  dddFaces : Array Nat
  deepSpecs : Array K4DeepSpec
  admAlphas : Array Nat
  deriving Inhabited

inductive K4EdgeKind where
  | a1
  | a2Xb0
  | a2Xb1
  | a2Psi (blkIdx a b : Nat)
  | a3
  | a3Ear
  | a3Ear2 (fc6Idx : Option Nat)
  deriving Inhabited

structure K4TransEdge where
  src : Nat
  dst : Nat
  kind : K4EdgeKind
  faceIdxs : Array Nat
  bndIdxs : Array Nat
  padIdxs : Array Nat
  piAngleNum : Int
  extraConst : Int
  cXb0 : Bool
  pbIn : Bool
  deriving Inhabited

structure K4SliceCert where
  kind : K4Kind
  nTarget : Nat
  B : Nat
  BFull : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  sMin : Nat
  exactS : Bool
  allowS1 : Bool
  maxC2 : Bool
  fLo : Nat
  fHi : Nat
  useN3 : Bool
  useIntCore : Bool
  kOff : Nat
  intCoreLe : Bool
  no00 : Bool
  mTau : Bool
  gThrPrice : Nat
  mOrig : Nat
  exclCoreTuples : List IntCoreTuple
  den : Int
  L : Int
  pTau : Array Int
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  dCoreByF : Array Int
  M : Int
  mAlphaList : Array Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  X : Array Int
  Y : Array Int
  Z : Array Int
  faceBounds : Array Int
  bndBounds : Array Int
  padBounds : Array Int
  condB : Array K4CondB
  condC : Array K4CondC
  intCoreRows : Array K4IntCoreRow
  psiBlocks : Array K4PsiBlock
  fc6Certs : Array K4FactoredC6Cert
  piPotentials : Array Int
  edges : Array K4TransEdge
  deriving Inhabited

def checkK4CondB (cert : K4SliceCert) (r : K4CondB) : Bool :=
  r.faceIdx < cert.faceBounds.size &&
  r.t0 < cert.Z.size && r.t1 < cert.Z.size && r.t2 < cert.Z.size &&
  (let base := if 0 < cert.fHi then cert.Fd else cert.Cs
   cert.faceBounds.getD r.faceIdx 0 -
     (base + cert.Z.getD r.t0 0 + cert.Z.getD r.t1 0 + cert.Z.getD r.t2 0) ≤ 0)

def checkK4CondC (cert : K4SliceCert) (r : K4CondC) : Bool :=
  r.tauIdx < cert.pTau.size &&
  r.tauIdx < cert.X.size && r.tauIdx < cert.Y.size && r.tauIdx < cert.Z.size &&
  (let lhs := upperPiRat (-2 * cert.pTau.getD r.tauIdx 0) cert.den +
     Int.ofNat r.tVal * cert.X.getD r.tauIdx 0 +
     2 * Int.ofNat r.bVal * cert.Y.getD r.tauIdx 0 +
     Int.ofNat r.rVal * cert.Z.getD r.tauIdx 0 +
     evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi r.tVal r.bVal
   lhs - cert.Dd ≤ 0)

def evalK4DeepSpecsAux (cert : K4SliceCert) (specs : Array K4DeepSpec) (i : Nat) (acc : Int) :
    Option Int :=
  if h : i < specs.size then
    let ds := specs[i]
    if cert.pTau.size ≤ ds.tauIdx || cert.X.size ≤ ds.tauIdx || cert.Y.size ≤ ds.tauIdx then
      none
    else
      let term := upperPiRat (-2 * cert.pTau.getD ds.tauIdx 0) cert.den +
        Int.ofNat ds.tVal * cert.X.getD ds.tauIdx 0 +
        2 * Int.ofNat ds.bVal * cert.Y.getD ds.tauIdx 0 +
        evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal
      evalK4DeepSpecsAux cert specs (i + 1) (acc + term)
  else some acc
termination_by specs.size - i

@[inline] def evalK4DeepSpecs (cert : K4SliceCert) (specs : Array K4DeepSpec) : Option Int :=
  evalK4DeepSpecsAux cert specs 0 0

def checkK4IntCoreRow (cert : K4SliceCert) (r : K4IntCoreRow) : Bool :=
  cert.fLo ≤ r.fVal && r.fVal ≤ cert.fHi &&
  r.fVal - cert.fLo < cert.dCoreByF.size &&
  match sumBoundIdxsArr cert.faceBounds r.dddFaces,
        evalK4DeepSpecs cert r.deepSpecs with
  | some fSum, some dSum =>
    let dc := cert.dCoreByF.getD (r.fVal - cert.fLo) 0
    let lhs := fSum + dSum
    if cert.mTau then
      allArray r.admAlphas fun ai =>
        ai < cert.mAlphaList.size && lhs + cert.mAlphaList.getD ai 0 - dc ≤ 0
    else
      lhs - dc ≤ 0
  | _, _ => false

def evalK4EdgeWeight (cert : K4SliceCert) (e : K4TransEdge) : Option Int :=
  match sumBoundIdxsArr cert.faceBounds e.faceIdxs,
        sumBoundIdxsArr cert.bndBounds e.bndIdxs,
        sumBoundIdxsArr cert.padBounds e.padIdxs with
  | some fSum, some bSum, some pSum =>
    let n2Pen : Int := if e.cXb0 then cert.mu2Lo - cert.mu2Hi else 0
    let n3Pen : Int := if cert.useN3 && e.pbIn && e.cXb0 then cert.mu3Lo - cert.mu3Hi else 0
    let ang : Int := if e.piAngleNum == 0 then 0 else upperPiRat e.piAngleNum cert.den
    let base := fSum + bSum + pSum + ang + e.extraConst + n2Pen + n3Pen
    match e.kind with
    | .a2Psi blkIdx a b =>
      if cert.psiBlocks.size ≤ blkIdx then none
      else
        let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
        if blk.nT ≤ a || blk.nT ≤ b then none
        else
          let dv := matGet blk.matD a b blk.halfNeg
          if dv ≤ blk.halfNeg then none
          else some (base + dv)
    | .a3Ear2 (some fc6Idx) =>
      if cert.fc6Certs.size ≤ fc6Idx then none
      else
        let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
        some (base + fc.outMax)
    | _ => some base
  | _, _, _ => none

def checkK4Edge (cert : K4SliceCert) (e : K4TransEdge) : Bool :=
  e.src < cert.piPotentials.size && e.dst < cert.piPotentials.size &&
  match evalK4EdgeWeight cert e with
  | none => false
  | some w => w ≤ cert.piPotentials.getD e.dst 0 - cert.piPotentials.getD e.src 0

def evalK4BudgetHi (cert : K4SliceCert) (fVal : Nat) : Int :=
  let coreRhs : Int :=
    if cert.useIntCore then cert.dCoreByF.getD (fVal - cert.fLo) 0
    else (if 0 < cert.fHi then Int.ofNat fVal * cert.Fd else 0) + Int.ofNat cert.d * cert.Dd
  let mTerm : Int := if cert.mTau then 0 else Int.ofNat cert.e1 * cert.M
  let c2Term : Int := if cert.maxC2 then cert.M2 else 0
  let neg2PiL : Int := upperPiRat (-2 * cert.L) cert.den
  let b0 : Int := Int.ofNat cert.B - Int.ofNat cert.a - Int.ofNat cert.e1 - 2 * Int.ofNat cert.e2
  Int.ofNat cert.K * cert.A +
    b0 * cert.Bp +
    (2 * Int.ofNat cert.d - 2 - Int.ofNat fVal) * cert.Cs +
    coreRhs + mTerm +
    Int.ofNat cert.a * cert.Leaf +
    Int.ofNat cert.e2 * cert.Me2 +
    c2Term -
    Int.ofNat cert.sMin * cert.lamEar -
    cert.lamG +
    neg2PiL

/-- Pure `O(E)` top-level K4 flow-duality slice verifier
(exact mirror of `FlowDuality.checkK4Slice`). -/
@[noinline] def checkK4Slice (cert : K4SliceCert) : Bool :=
  0 < cert.den &&
  1 ≤ cert.d &&
  cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B &&
  cert.fLo ≤ cert.fHi &&
  cert.sMin ≤ 2 &&
  (match cert.kind with
   | .v4f => cert.B == cert.BFull && cert.exclCoreTuples.isEmpty
   | .v5Excl => cert.B == cert.BFull && cert.useIntCore
   | .v4fCm4 =>
     cert.exclCoreTuples.isEmpty &&
     cert.mOrig == 3 && cert.a == 1 && cert.e2 == 0 &&
     cert.B + 1 == cert.BFull &&
     cert.K + cert.d + cert.a + cert.BFull == cert.nTarget) &&
  (if cert.d == 1 then
     cert.fLo == 0 && cert.fHi == 0 && !cert.useIntCore && cert.condB.isEmpty
   else true) &&
  (if cert.no00 then
     !cert.allowS1 && !cert.maxC2 && cert.a == 0 && cert.e2 == 0 && cert.e1 ≤ 2
   else true) &&
  (if cert.mTau then
     cert.useIntCore && cert.e1 == 1 && cert.e2 == 0 && cert.a == 0 &&
     !cert.maxC2 && cert.M == 0 && !cert.mAlphaList.isEmpty
   else cert.mAlphaList.isEmpty) &&
  0 ≤ cert.mu2Lo && 0 ≤ cert.mu2Hi && 0 ≤ cert.mu3Lo && 0 ≤ cert.mu3Hi &&
  (if cert.exactS then cert.sMin == 1 else 0 ≤ cert.lamEar) &&
  (if cert.gThrPrice == 0 then cert.lamG == 0 else 0 ≤ cert.lamG) &&
  (if cert.maxC2 then true else cert.M2 == 0) &&
  (if cert.e1 == 0 then cert.M == 0 else true) &&
  (if cert.a == 0 then cert.Leaf == 0 else true) &&
  (if cert.e2 == 0 then cert.Me2 == 0 else true) &&
  (if 0 < cert.mu3Lo || 0 < cert.mu3Hi then cert.useN3 else true) &&
  (if 0 < cert.mu2Lo || 0 < cert.mu2Hi || 0 < cert.mu3Lo || 0 < cert.mu3Hi then
     2 ≤ cert.d else true) &&
  (if cert.useIntCore then
     cert.kOff ≤ 4 && cert.fHi - cert.fLo + 1 ≤ cert.dCoreByF.size
   else true) &&
  allArray cert.psiBlocks checkK4PsiBlock &&
  allArray cert.fc6Certs checkK4FactoredC6 &&
  (if cert.useIntCore then
     allArray cert.intCoreRows (checkK4IntCoreRow cert)
   else
     allArray cert.condB (checkK4CondB cert) &&
     allArray cert.condC (checkK4CondC cert)) &&
  allArray cert.edges (checkK4Edge cert) &&
  allIdx (cert.fHi - cert.fLo + 1) fun df =>
    evalK4BudgetHi cert (cert.fLo + df) < 0

@[noinline] def checkCoreUnion (parent peeled excl : List IntCoreTuple) : Bool :=
  parent.all fun t => peeled.contains t || excl.contains t

/-! ### Decoded `Array Int` Parser for `K4SliceCert` -/

def decodeK4Kind (data : Array Int) (pos : Nat) : Option (K4Kind × Nat) :=
  match readNat data pos with
  | some (101, p) | some (0, p) => some (.v4f, p)
  | some (102, p) | some (1, p) => some (.v5Excl, p)
  | some (103, p) | some (2, p) => some (.v4fCm4, p)
  | _ => none

def decodeIntCoreTuple (data : Array Int) (pos : Nat) : Option (IntCoreTuple × Nat) := do
  let (graphId, p) ← readNat data pos
  let (degs, p) ← readNatArray data p
  let (branches, p) ← readNatArray data p
  let (dddFaces, p) ← readNat data p
  some ({ graphId, degs, branches, dddFaces }, p)

def decodeK4CondB (data : Array Int) (pos : Nat) : Option (K4CondB × Nat) := do
  let (t0, p) ← readNat data pos
  let (t1, p) ← readNat data p
  let (t2, p) ← readNat data p
  let (faceIdx, p) ← readNat data p
  some ({ t0, t1, t2, faceIdx }, p)

def decodeK4CondC (data : Array Int) (pos : Nat) : Option (K4CondC × Nat) := do
  let (tauIdx, p) ← readNat data pos
  let (tVal, p) ← readNat data p
  let (bVal, p) ← readNat data p
  let (rVal, p) ← readNat data p
  some ({ tauIdx, tVal, bVal, rVal }, p)

def decodeK4DeepSpec (data : Array Int) (pos : Nat) : Option (K4DeepSpec × Nat) := do
  let (tauIdx, p) ← readNat data pos
  let (tVal, p) ← readNat data p
  let (bVal, p) ← readNat data p
  some ({ tauIdx, tVal, bVal }, p)

def decodeK4IntCoreRow (data : Array Int) (pos : Nat) : Option (K4IntCoreRow × Nat) := do
  let (fVal, p) ← readNat data pos
  let (tuple, p) ← decodeIntCoreTuple data p
  let (dddFaces, p) ← readNatArray data p
  let (deepSpecs, p) ← readArray decodeK4DeepSpec data p
  let (admAlphas, p) ← readNatArray data p
  some ({ fVal, tuple, dddFaces, deepSpecs, admAlphas }, p)

def decodeK4PsiBlock (data : Array Int) (pos : Nat) : Option (K4PsiBlock × Nat) := do
  let (nT, p) ← readNat data pos
  let (halfNeg, p) ← readInt data p
  let (firstEdges, p) ← readArray readNatNatInt data p
  let (midEdges, p) ← readArray readNatNatInt data p
  let (lastEdges, p) ← readArray readNatNatInt data p
  let (matM, p) ← readSquareMat data nT p
  let (matFM, p) ← readSquareMat data nT p
  let (matD, p) ← readSquareMat data nT p
  some ({ nT, halfNeg, firstEdges, midEdges, lastEdges, matM, matFM, matD }, p)

def decodeK4FactoredC6Cert (data : Array Int) (pos : Nat) : Option (K4FactoredC6Cert × Nat) := do
  let (nStates, p) ← readNat data pos
  let (halfNeg, p) ← readInt data p
  let (initWeights, p) ← readArray readNatIntPair data p
  let (stepLayers, p) ← readArray (readArray readNatNatInt) data p
  let (layerTables, p) ← readArray readIntArray data p
  let (outMax, p) ← readInt data p
  some ({ nStates, halfNeg, initWeights, stepLayers, layerTables, outMax }, p)

def decodeK4EdgeKind (data : Array Int) (pos : Nat) : Option (K4EdgeKind × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.a1, p)
  | some (1, p) => some (.a2Xb0, p)
  | some (2, p) => some (.a2Xb1, p)
  | some (3, p) => do
    let (blkIdx, p) ← readNat data p
    let (a, p) ← readNat data p
    let (b, p) ← readNat data p
    some (.a2Psi blkIdx a b, p)
  | some (4, p) => some (.a3, p)
  | some (5, p) => some (.a3Ear, p)
  | some (6, p) => do
    let (hasIdx, p) ← readBool data p
    if hasIdx then
      let (fc6Idx, p) ← readNat data p
      some (.a3Ear2 (some fc6Idx), p)
    else
      some (.a3Ear2 none, p)
  | _ => none

def decodeK4TransEdge (data : Array Int) (pos : Nat) : Option (K4TransEdge × Nat) := do
  let (src, p) ← readNat data pos
  let (dst, p) ← readNat data p
  let (kind, p) ← decodeK4EdgeKind data p
  let (faceIdxs, p) ← readNatArray data p
  let (bndIdxs, p) ← readNatArray data p
  let (padIdxs, p) ← readNatArray data p
  let (piAngleNum, p) ← readInt data p
  let (extraConst, p) ← readInt data p
  let (cXb0, p) ← readBool data p
  let (pbIn, p) ← readBool data p
  some ({ src, dst, kind, faceIdxs, bndIdxs, padIdxs, piAngleNum, extraConst, cXb0, pbIn }, p)

structure K4HdrA where
  kind : K4Kind
  nTarget : Nat
  B : Nat
  BFull : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  sMin : Nat
  exactS : Bool
  allowS1 : Bool
  maxC2 : Bool
  fLo : Nat
  fHi : Nat
  useN3 : Bool
  useIntCore : Bool
  kOff : Nat
  intCoreLe : Bool
  no00 : Bool
  mTau : Bool
  gThrPrice : Nat
  mOrig : Nat
  exclCoreTuples : List IntCoreTuple

structure K4HdrB where
  den : Int
  L : Int
  pTau : Array Int
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  dCoreByF : Array Int
  M : Int
  mAlphaList : Array Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int

def decodeK4HdrA (data : Array Int) (pos : Nat) : Option (K4HdrA × Nat) := do
  let (kind, p) ← decodeK4Kind data pos
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (BFull, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (e1, p) ← readNat data p
  let (a, p) ← readNat data p
  let (e2, p) ← readNat data p
  let (sMin, p) ← readNat data p
  let (exactS, p) ← readBool data p
  let (allowS1, p) ← readBool data p
  let (maxC2, p) ← readBool data p
  let (fLo, p) ← readNat data p
  let (fHi, p) ← readNat data p
  let (useN3, p) ← readBool data p
  let (useIntCore, p) ← readBool data p
  let (kOff, p) ← readNat data p
  let (intCoreLe, p) ← readBool data p
  let (no00, p) ← readBool data p
  let (mTau, p) ← readBool data p
  let (gThrPrice, p) ← readNat data p
  let (mOrig, p) ← readNat data p
  let (exclCoreTuples, p) ← readList decodeIntCoreTuple data p
  some ({
    kind, nTarget, B, BFull, K, d, e1, a, e2, sMin, exactS, allowS1, maxC2,
    fLo, fHi, useN3, useIntCore, kOff, intCoreLe, no00, mTau, gThrPrice, mOrig,
    exclCoreTuples
  }, p)

def decodeK4HdrB (data : Array Int) (pos : Nat) : Option (K4HdrB × Nat) := do
  let (den, p) ← readInt data pos
  let (L, p) ← readInt data p
  let (pTau, p) ← readIntArray data p
  let (A, p) ← readInt data p
  let (Bp, p) ← readInt data p
  let (Cs, p) ← readInt data p
  let (Fd, p) ← readInt data p
  let (Dd, p) ← readInt data p
  let (dCoreByF, p) ← readIntArray data p
  let (M, p) ← readInt data p
  let (mAlphaList, p) ← readIntArray data p
  let (Leaf, p) ← readInt data p
  let (Me2, p) ← readInt data p
  let (M2, p) ← readInt data p
  let (lamEar, p) ← readInt data p
  let (lamG, p) ← readInt data p
  let (mu2Lo, p) ← readInt data p
  let (mu2Hi, p) ← readInt data p
  let (mu3Lo, p) ← readInt data p
  let (mu3Hi, p) ← readInt data p
  some ({
    den, L, pTau, A, Bp, Cs, Fd, Dd, dCoreByF, M, mAlphaList,
    Leaf, Me2, M2, lamEar, lamG, mu2Lo, mu2Hi, mu3Lo, mu3Hi
  }, p)

def decodeK4SliceCert (data : Array Int) : Option K4SliceCert := do
  let (ha, p) ← decodeK4HdrA data 0
  let (hb, p) ← decodeK4HdrB data p
  let (X, p) ← readIntArray data p
  let (Y, p) ← readIntArray data p
  let (Z, p) ← readIntArray data p
  let (faceBounds, p) ← readIntArray data p
  let (bndBounds, p) ← readIntArray data p
  let (padBounds, p) ← readIntArray data p
  let (condB, p) ← readArray decodeK4CondB data p
  let (condC, p) ← readArray decodeK4CondC data p
  let (intCoreRows, p) ← readArray decodeK4IntCoreRow data p
  let (psiBlocks, p) ← readArray decodeK4PsiBlock data p
  let (fc6Certs, p) ← readArray decodeK4FactoredC6Cert data p
  let (piPotentials, p) ← readIntArray data p
  let (edges, p) ← readArray decodeK4TransEdge data p
  if p == data.size then
    some {
      kind := ha.kind, nTarget := ha.nTarget, B := ha.B, BFull := ha.BFull,
      K := ha.K, d := ha.d, e1 := ha.e1, a := ha.a, e2 := ha.e2, sMin := ha.sMin,
      exactS := ha.exactS, allowS1 := ha.allowS1, maxC2 := ha.maxC2,
      fLo := ha.fLo, fHi := ha.fHi, useN3 := ha.useN3, useIntCore := ha.useIntCore,
      kOff := ha.kOff, intCoreLe := ha.intCoreLe, no00 := ha.no00, mTau := ha.mTau,
      gThrPrice := ha.gThrPrice, mOrig := ha.mOrig, exclCoreTuples := ha.exclCoreTuples,
      den := hb.den, L := hb.L, pTau := hb.pTau, A := hb.A, Bp := hb.Bp, Cs := hb.Cs,
      Fd := hb.Fd, Dd := hb.Dd, dCoreByF := hb.dCoreByF, M := hb.M,
      mAlphaList := hb.mAlphaList, Leaf := hb.Leaf, Me2 := hb.Me2, M2 := hb.M2,
      lamEar := hb.lamEar, lamG := hb.lamG, mu2Lo := hb.mu2Lo, mu2Hi := hb.mu2Hi,
      mu3Lo := hb.mu3Lo, mu3Hi := hb.mu3Hi,
      X, Y, Z, faceBounds, bndBounds, padBounds, condB, condC, intCoreRows,
      psiBlocks, fc6Certs, piPotentials, edges
    }
  else none

/-- Direct decoded-`Array Int` checker for a K4 flow-duality slice. -/
@[noinline] def checkK4SliceFromArray (data : Array Int) : Bool :=
  match decodeK4SliceCert data with
  | none => false
  | some cert => checkK4Slice cert

/-! ### Compact Quantized Potential Decoder & Online Reconstructors (`G = 2^b`, `Pi` 0&2, `Psi` off-diag `M`, online `fc6`) -/

/-- Decoded quantized K4 potential slice (`Pi` layers 0 & 2, `Psi` off-diagonal `M`). -/
structure K4PotSlice where
  sid : Nat
  nPB : Nat
  nQ : Nat
  nT : Nat
  nBlk : Nat
  gBits : Nat
  sent : Int
  pi02 : Array Int
  psiMnd : Array Int
  deriving Inhabited

def decodeK4PotAux (a : Array Int) : Nat → Nat → Array K4PotSlice → Option (Array K4PotSlice)
  | 0, p, out => if p == a.size then some out else none
  | rem + 1, p, out =>
    if p + 7 > a.size then none
    else
      match readNat a p, readNat a (p + 1), readNat a (p + 2),
            readNat a (p + 3), readNat a (p + 4), readNat a (p + 5),
            readInt a (p + 6) with
      | some (sid, _), some (nPB, _), some (nQ, _), some (nT, _),
        some (nBlk, _), some (gBits, _), some (sent, pData) =>
        let piLen := nPB * 2 * nQ
        let mLen := if nT > 1 then nBlk * nT * (nT - 1) else 0
        if pData + piLen + mLen > a.size then none
        else
          let pi02 := a.extract pData (pData + piLen)
          let psiMnd := a.extract (pData + piLen) (pData + piLen + mLen)
          decodeK4PotAux a rem (pData + piLen + mLen)
            (out.push ⟨sid, nPB, nQ, nT, nBlk, gBits, sent, pi02, psiMnd⟩)
      | _, _, _, _, _, _, _ => none

/-- Decode quantized K4 potential payload (`G = 2^gBits`, `Pi` layers 0 & 2, `Psi` off-diag `M`). -/
@[noinline] def decodeK4Pot (a : Array Int) : Option (Array K4PotSlice) :=
  match readNat a 0 with
  | none => none
  | some (ns, p) => decodeK4PotAux a ns p (Array.emptyWithCapacity ns)

@[inline] def gScaleOfBits (gBits : Nat) : Int :=
  Int.ofNat (Nat.shiftLeft 1 gBits)

def scalePi02Aux (pi02 : Array Int) (gScale : Int) (nPB nQ pb q : Nat)
    (pi0 pi2 : Array Int) : Array Int × Array Int :=
  if pb < nPB then
    if q < nQ then
      let off := pb * 2 * nQ
      let v0 := pi02.getD (off + q) 0 * gScale
      let v2 := pi02.getD (off + nQ + q) 0 * gScale
      let dst := pb * nQ + q
      scalePi02Aux pi02 gScale nPB nQ pb (q + 1) (pi0.set! dst v0) (pi2.set! dst v2)
    else
      scalePi02Aux pi02 gScale nPB nQ (pb + 1) 0 pi0 pi2
  else (pi0, pi2)
termination_by (nPB - pb, nQ - q)

/-- Expand quantized `pi02` into scaled `Pi_0` and `Pi_2` arrays of size `nPB * nQ`. -/
@[noinline] def expandK4Pi02 (s : K4PotSlice) : Option (Array Int × Array Int) :=
  let nPQ := s.nPB * s.nQ
  if s.pi02.size != nPQ * 2 then none
  else
    let gScale := gScaleOfBits s.gBits
    some (scalePi02Aux s.pi02 gScale s.nPB s.nQ 0 0
      (Array.replicate nPQ 0) (Array.replicate nPQ 0))

def relaxPi1PBAux (nQ : Nat) (halfNeg : Int) (pi0 : Array Int)
    (q1 q2 : Nat) (w : Int) (nPB pb : Nat) (pi1 : Array Int) : Array Int :=
  if pb < nPB then
    let nv := pi0.getD (pb * nQ + q1) 0 + w
    let idx := pb * nQ + q2
    let cur := pi1.getD idx halfNeg
    let pi1' := if cur ≤ halfNeg || cur < nv then pi1.set! idx nv else pi1
    relaxPi1PBAux nQ halfNeg pi0 q1 q2 w nPB (pb + 1) pi1'
  else pi1
termination_by nPB - pb

def computeK4Pi1Aux (nPB nQ : Nat) (halfNeg : Int) (pi0 : Array Int)
    (a1Edges : Array (Nat × Nat × Int)) (i : Nat) (pi1 : Array Int) : Option (Array Int) :=
  if h : i < a1Edges.size then
    let (q1, q2, w) := a1Edges[i]
    if nQ ≤ q1 || nQ ≤ q2 then none
    else
      let pi1' := relaxPi1PBAux nQ halfNeg pi0 q1 q2 w nPB 0 pi1
      computeK4Pi1Aux nPB nQ halfNeg pi0 a1Edges (i + 1) pi1'
  else some pi1
termination_by a1Edges.size - i

/-- Recompute `Pi_1[pb, q2] = max_{(q1 -> q2, w) ∈ A1} (Pi_0[pb, q1] + w)` online in `O(nPB * |A1|)`. -/
@[noinline] def computeK4Pi1 (nPB nQ : Nat) (halfNeg : Int) (pi0 : Array Int)
    (a1Edges : Array (Nat × Nat × Int)) : Option (Array Int) :=
  if halfNeg ≥ 0 || pi0.size != nPB * nQ then none
  else computeK4Pi1Aux nPB nQ halfNeg pi0 a1Edges 0 (Array.replicate (nPB * nQ) (halfNeg * 2))

def packPiLayersAux (nPB nQ pb lay q : Nat) (pi0 pi1 pi2 : Array Int)
    (out : Array Int) : Array Int :=
  if pb < nPB then
    if lay < 3 then
      if q < nQ then
        let v :=
          if lay == 0 then pi0.getD (pb * nQ + q) 0
          else if lay == 1 then pi1.getD (pb * nQ + q) 0
          else pi2.getD (pb * nQ + q) 0
        packPiLayersAux nPB nQ pb lay (q + 1) pi0 pi1 pi2 (out.push v)
      else
        packPiLayersAux nPB nQ pb (lay + 1) 0 pi0 pi1 pi2 out
    else
      packPiLayersAux nPB nQ (pb + 1) 0 0 pi0 pi1 pi2 out
  else out
termination_by (nPB - pb, 3 - lay, nQ - q)

/-- Pack `(Pi_0, Pi_1, Pi_2)` into flat `piPotentials[(pb * 3 + layer) * nQ + q]` layout. -/
@[noinline] def packPiLayers (nPB nQ : Nat) (pi0 pi1 pi2 : Array Int) : Array Int :=
  packPiLayersAux nPB nQ 0 0 0 pi0 pi1 pi2 (Array.emptyWithCapacity (nPB * 3 * nQ))

def unpackPsiMRowAux (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i j off : Nat) (row : Array Int) : Array Int × Nat :=
  if j < nT then
    if i == j then
      unpackPsiMRowAux nT negInf sent gScale mnd i (j + 1) off (row.push 0)
    else
      let raw := mnd.getD off sent
      let v := if raw == sent then negInf else raw * gScale
      unpackPsiMRowAux nT negInf sent gScale mnd i (j + 1) (off + 1) (row.push v)
  else (row, off)
termination_by nT - j

def unpackPsiMAux (nT : Nat) (negInf sent gScale : Int) (mnd : Array Int)
    (i off : Nat) (mat : Array (Array Int)) : Array (Array Int) :=
  if i < nT then
    let (row, off') := unpackPsiMRowAux nT negInf sent gScale mnd i 0 off (Array.emptyWithCapacity nT)
    unpackPsiMAux nT negInf sent gScale mnd (i + 1) off' (mat.push row)
  else mat
termination_by nT - i

def buildPsiFMInnerAux (nT : Nat) (halfNeg : Int) (rowM : Array Int)
    (w : Int) (v : Nat) (rowFM : Array Int) : Array Int :=
  if v < nT then
    let muv := rowM.getD v (halfNeg * 2)
    let rowFM' :=
      if halfNeg < muv then
        let nv := w + muv
        let cur := rowFM.getD v (halfNeg * 2)
        if cur ≤ halfNeg || cur < nv then rowFM.set! v nv else rowFM
      else rowFM
    buildPsiFMInnerAux nT halfNeg rowM w (v + 1) rowFM'
  else rowFM
termination_by nT - v

def buildPsiFMAux (nT : Nat) (halfNeg : Int) (matM : Array (Array Int))
    (firstEdges : Array (Nat × Nat × Int)) (i : Nat) (matFM : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if h : i < firstEdges.size then
    let (a, u, w) := firstEdges[i]
    if nT ≤ a || nT ≤ u then none
    else
      let rowM := matM.getD u #[]
      let rowFM := matFM.getD a #[]
      let rowFM' := buildPsiFMInnerAux nT halfNeg rowM w 0 rowFM
      buildPsiFMAux nT halfNeg matM firstEdges (i + 1) (matFM.set! a rowFM')
  else some matFM
termination_by firstEdges.size - i

def buildPsiDInnerAux (nT : Nat) (halfNeg : Int) (v b : Nat) (w : Int)
    (a : Nat) (matFM matD : Array (Array Int)) : Array (Array Int) :=
  if a < nT then
    let fav := matGet matFM a v (halfNeg * 2)
    let matD' :=
      if halfNeg < fav then
        let nv := fav + w
        let rowD := matD.getD a #[]
        let cur := rowD.getD b (halfNeg * 2)
        if cur ≤ halfNeg || cur < nv then matD.set! a (rowD.set! b nv) else matD
      else matD
    buildPsiDInnerAux nT halfNeg v b w (a + 1) matFM matD'
  else matD
termination_by nT - a

def buildPsiDAux (nT : Nat) (halfNeg : Int) (matFM : Array (Array Int))
    (lastEdges : Array (Nat × Nat × Int)) (i : Nat) (matD : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if h : i < lastEdges.size then
    let (v, b, w) := lastEdges[i]
    if nT ≤ v || nT ≤ b then none
    else
      let matD' := buildPsiDInnerAux nT halfNeg v b w 0 matFM matD
      buildPsiDAux nT halfNeg matFM lastEdges (i + 1) matD'
  else some matD
termination_by lastEdges.size - i

/-- Reconstruct a full `K4PsiBlock` (`M`, `FM`, `D`) from packed off-diagonal `M`
in `O(nT * |E_psi|)` zero-Floyd-Warshall time. -/
@[noinline] def reconstructK4PsiBlock (nT : Nat) (halfNeg sent gScale : Int)
    (mnd : Array Int) (mndOff : Nat)
    (firstEdges midEdges lastEdges : Array (Nat × Nat × Int)) : Option K4PsiBlock :=
  let mLen := if nT > 1 then nT * (nT - 1) else 0
  if halfNeg ≥ 0 || mndOff + mLen > mnd.size then none
  else
    let negInf := halfNeg * 2
    let matM := unpackPsiMAux nT negInf sent gScale mnd 0 mndOff (Array.emptyWithCapacity nT)
    let emptyMat := Array.replicate nT (Array.replicate nT negInf)
    match buildPsiFMAux nT halfNeg matM firstEdges 0 emptyMat with
    | none => none
    | some matFM =>
      match buildPsiDAux nT halfNeg matFM lastEdges 0 emptyMat with
      | none => none
      | some matD =>
        some { nT, halfNeg, firstEdges, midEdges, lastEdges, matM, matFM, matD }

@[inline] def fc6Idx (C1 C2 bp bc c1 c2 : Nat) : Nat :=
  ((bp * 2 + bc) * C1 + c1) * C2 + c2

@[inline] def fc6GetW (edgeW : Array (Array (Array (Array Int))))
    (i kd bp bn : Nat) (negInf : Int) : Int :=
  (((edgeW.getD i #[]).getD kd #[]).getD bp #[]).getD bn negInf

@[inline] def fc6RelaxMax (arr : Array Int) (idx : Nat) (halfNeg nv : Int) : Array Int :=
  let cur := arr.getD idx (halfNeg * 2)
  if cur ≤ halfNeg || cur < nv then arr.set! idx nv else arr

def fc6InitBnAux (g e1Max e2Flag C1 C2 bPrev b0 kd0 dc1 dc2 : Nat)
    (singleMode : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (bn : Nat) (cur : Array Int) : Array Int :=
  if bn < 2 then
    let skip :=
      (singleMode && ((b0 == 1 && bn == 1) || (bPrev == 1 && bn == 1))) ||
      (g == 1 && singleMode && bn == 1 && 1 ≤ dc1 + dc2)
    let cur' :=
      if skip then cur
      else
        let w0 := fc6GetW edgeW 0 kd0 bPrev bn (halfNeg * 2)
        if halfNeg < w0 then
          fc6RelaxMax cur (fc6Idx C1 C2 b0 bn dc1 dc2) halfNeg w0
        else cur
    fc6InitBnAux g e1Max e2Flag C1 C2 bPrev b0 kd0 dc1 dc2 singleMode halfNeg edgeW (bn + 1) cur'
  else cur
termination_by 2 - bn

def fc6InitKdAux (g e1Max e2Flag C1 C2 bPrev b0 : Nat)
    (singleMode : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (kd0 : Nat) (cur : Array Int) : Array Int :=
  if kd0 < 3 then
    let bkd := if 0 < kd0 then 1 else 0
    let dc1 := if kd0 == 1 then 1 else 0
    let dc2 := if kd0 == 2 then 1 else 0
    let skip :=
      bkd != b0 || e1Max < dc1 || e2Flag < dc2 ||
      (singleMode && bPrev == 1 && 1 ≤ dc1 + dc2)
    let cur' :=
      if skip then cur
      else fc6InitBnAux g e1Max e2Flag C1 C2 bPrev b0 kd0 dc1 dc2 singleMode halfNeg edgeW 0 cur
    fc6InitKdAux g e1Max e2Flag C1 C2 bPrev b0 singleMode halfNeg edgeW (kd0 + 1) cur'
  else cur
termination_by 3 - kd0

def fc6StepBnAux (e1Max e2Flag C1 C2 bPrev stepIdx bp bc kd nc1 nc2 : Nat)
    (singleMode isLast : Bool) (halfNeg pv : Int)
    (edgeW : Array (Array (Array (Array Int)))) (bn : Nat) (nxt : Array Int) : Array Int :=
  if bn < 2 then
    let skip :=
      (singleMode && bc == 1 && bn == 1) ||
      (isLast && singleMode && bn == 1 && (bPrev == 1 || 1 ≤ nc1 + nc2))
    let nxt' :=
      if skip then nxt
      else
        let wi := fc6GetW edgeW stepIdx kd bp bn (halfNeg * 2)
        if halfNeg < wi then
          fc6RelaxMax nxt (fc6Idx C1 C2 bc bn nc1 nc2) halfNeg (pv + wi)
        else nxt
    fc6StepBnAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc kd nc1 nc2 singleMode isLast halfNeg pv edgeW (bn + 1) nxt'
  else nxt
termination_by 2 - bn

def fc6StepKdAux (e1Max e2Flag C1 C2 bPrev stepIdx bp bc c1 c2 : Nat)
    (singleMode isLast : Bool) (halfNeg pv : Int)
    (edgeW : Array (Array (Array (Array Int)))) (kd : Nat) (nxt : Array Int) : Array Int :=
  if kd < 3 then
    let bkd := if 0 < kd then 1 else 0
    let nc1 := c1 + (if kd == 1 then 1 else 0)
    let nc2 := c2 + (if kd == 2 then 1 else 0)
    let skip :=
      bkd != bc || e1Max < nc1 || e2Flag < nc2 ||
      (singleMode && bPrev == 1 && 1 ≤ nc1 + nc2)
    let nxt' :=
      if skip then nxt
      else fc6StepBnAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc kd nc1 nc2 singleMode isLast halfNeg pv edgeW 0 nxt
    fc6StepKdAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc c1 c2 singleMode isLast halfNeg pv edgeW (kd + 1) nxt'
  else nxt
termination_by 3 - kd

def fc6StepStateAux (e1Max e2Flag C1 C2 bPrev stepIdx : Nat)
    (singleMode isLast : Bool) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) (cur : Array Int)
    (bp bc c1 c2 : Nat) (nxt : Array Int) : Array Int :=
  if bp < 2 then
    if bc < 2 then
      if c1 < C1 then
        if c2 < C2 then
          let pv := cur.getD (fc6Idx C1 C2 bp bc c1 c2) (halfNeg * 2)
          let nxt' :=
            if halfNeg < pv then
              fc6StepKdAux e1Max e2Flag C1 C2 bPrev stepIdx bp bc c1 c2 singleMode isLast halfNeg pv edgeW 0 nxt
            else nxt
          fc6StepStateAux e1Max e2Flag C1 C2 bPrev stepIdx singleMode isLast halfNeg edgeW cur bp bc c1 (c2 + 1) nxt'
        else fc6StepStateAux e1Max e2Flag C1 C2 bPrev stepIdx singleMode isLast halfNeg edgeW cur bp bc (c1 + 1) 0 nxt
      else fc6StepStateAux e1Max e2Flag C1 C2 bPrev stepIdx singleMode isLast halfNeg edgeW cur bp (bc + 1) 0 0 nxt
    else fc6StepStateAux e1Max e2Flag C1 C2 bPrev stepIdx singleMode isLast halfNeg edgeW cur (bp + 1) 0 0 0 nxt
  else nxt
termination_by (2 - bp, 2 - bc, C1 - c1, C2 - c2)

def fc6RunStepsAux (g e1Max e2Flag C1 C2 dpSz bPrev : Nat)
    (singleMode : Bool) (halfNeg : Int) (edgeW : Array (Array (Array (Array Int))))
    (i : Nat) (cur : Array Int) : Array Int :=
  if i < g then
    let isLast := i == g - 1
    let nxt := fc6StepStateAux e1Max e2Flag C1 C2 bPrev i singleMode isLast halfNeg edgeW cur 0 0 0 0
      (Array.replicate dpSz (halfNeg * 2))
    fc6RunStepsAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW (i + 1) nxt
  else cur
termination_by g - i

def fc6ExtractMaxAux (C1 C2 bPrev bgm1 bNext : Nat) (singleMode : Bool)
    (halfNeg : Int) (cur : Array Int) (c1 c2 : Nat) (best : Int) : Int :=
  if c1 < C1 then
    if c2 < C2 then
      let skip :=
        (singleMode && bPrev == 1 && 1 ≤ c1 + c2) ||
        (singleMode && bNext == 1 && (bPrev == 1 || 1 ≤ c1 + c2))
      let best' :=
        if skip then best
        else
          let v := cur.getD (fc6Idx C1 C2 bgm1 bNext c1 c2) (halfNeg * 2)
          if best < v then v else best
      fc6ExtractMaxAux C1 C2 bPrev bgm1 bNext singleMode halfNeg cur c1 (c2 + 1) best'
    else fc6ExtractMaxAux C1 C2 bPrev bgm1 bNext singleMode halfNeg cur (c1 + 1) 0 best
  else best
termination_by (C1 - c1, C2 - c2)

def fc6FillRowAux (nP C1 C2 bPrev : Nat) (singleMode : Bool) (halfNeg : Int)
    (cur : Array Int) (pR : Nat) (row : Array Int) : Array Int :=
  if pR < nP then
    let bgm1 := pR / 2
    let bNext := pR % 2
    let best :=
      if singleMode && bgm1 == 1 && bNext == 1 then halfNeg * 2
      else fc6ExtractMaxAux C1 C2 bPrev bgm1 bNext singleMode halfNeg cur 0 0 (halfNeg * 2)
    fc6FillRowAux nP C1 C2 bPrev singleMode halfNeg cur (pR + 1) (row.set! pR best)
  else row
termination_by nP - pR

def fc6FillAllAux (g e1Max e2Flag nP C1 C2 dpSz : Nat) (singleMode : Bool) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) (pL : Nat)
    (outMat : Array (Array Int)) : Array (Array Int) :=
  if pL < nP then
    let bPrev := pL / 2
    let b0 := pL % 2
    let outMat' :=
      if singleMode && bPrev == 1 && b0 == 1 then outMat
      else
        let cur0 := fc6InitKdAux g e1Max e2Flag C1 C2 bPrev b0 singleMode halfNeg edgeW 0
          (Array.replicate dpSz (halfNeg * 2))
        let curF := fc6RunStepsAux g e1Max e2Flag C1 C2 dpSz bPrev singleMode halfNeg edgeW 1 cur0
        let row := fc6FillRowAux nP C1 C2 bPrev singleMode halfNeg curF 0 (Array.replicate nP (halfNeg * 2))
        outMat.set! pL row
    fc6FillAllAux g e1Max e2Flag nP C1 C2 dpSz singleMode halfNeg edgeW (pL + 1) outMat'
  else outMat
termination_by nP - pL

def fc6IdentAux (nP i : Nat) (outMat : Array (Array Int)) : Array (Array Int) :=
  if i < nP then
    let row := (outMat.getD i #[]).set! i 0
    fc6IdentAux nP (i + 1) (outMat.set! i row)
  else outMat
termination_by nP - i

/-- Online finite forward DAG DP for factored `C6` caps (`0 B` certificate materialization).
Exact pure-`Init` mirror of the offline `fc6` extractor. -/
@[noinline] def evalK4Fc6OutMax (g e1Max e2Flag : Nat) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) : Array (Array Int) :=
  let singleMode := e1Max + e2Flag == 1
  let nP := if singleMode then 3 else 4
  let negInf := halfNeg * 2
  let initMat := Array.replicate nP (Array.replicate nP negInf)
  if g == 0 then
    fc6IdentAux nP 0 initMat
  else
    let C1 := e1Max + 1
    let C2 := e2Flag + 1
    let dpSz := 4 * C1 * C2
    fc6FillAllAux g e1Max e2Flag nP C1 C2 dpSz singleMode halfNeg edgeW 0 initMat


/-! ### Typed `Array Int` K4 Bundle Decoder & Factored Verifier (Zero `.bin` Side-Channel) -/

structure K4PsiRaw where
  firstEdges : Array (Nat × Nat × Int)
  midEdges : Array (Nat × Nat × Int)
  lastEdges : Array (Nat × Nat × Int)
  deriving Inhabited

structure K4A2Raw where
  isPsi : Bool
  q2 : Nat
  q3 : Nat
  cXb0 : Bool
  w0 : Int
  blkIdx : Nat
  uT : Nat
  vT : Nat
  deriving Inhabited

structure K4UniqCap where
  gCount : Nat
  edgeW : Array (Array (Array (Array Int)))
  deriving Inhabited

structure K4BundleSlice where
  kind : K4Kind
  nTarget : Nat
  B : Nat
  BFull : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  sMin : Nat
  exactS : Bool
  allowS1 : Bool
  maxC2 : Bool
  fLo : Nat
  fHi : Nat
  useN3 : Bool
  useIntCore : Bool
  kOff : Nat
  intCoreLe : Bool
  no00 : Bool
  mTau : Bool
  gThrPrice : Nat
  mOrig : Nat
  nP : Nat
  nQ : Nat
  nT : Nat
  den : Int
  L : Int
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  M : Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  halfNeg : Int
  dCoreByF : Array Int
  mAlphaList : Array Int
  pTau : Array Int
  X : Array Int
  Y : Array Int
  Z : Array Int
  faceBounds : Array Int
  condB : Array K4CondB
  condC : Array K4CondC
  intCoreRows : Array K4IntCoreRow
  psiRaw : Array K4PsiRaw
  a1Edges : Array (Nat × Nat × Int)
  a2Edges : Array K4A2Raw
  a3Edges : Array (Nat × Nat × Int)
  uniqCaps : Array K4UniqCap
  facTaus : Array (Nat × Nat × Nat × Int)
  deriving Inhabited

def decodeK4PsiRaw (data : Array Int) (pos : Nat) : Option (K4PsiRaw × Nat) := do
  let (firstEdges, p) ← readArray readNatNatInt data pos
  let (midEdges, p) ← readArray readNatNatInt data p
  let (lastEdges, p) ← readArray readNatNatInt data p
  some ({ firstEdges, midEdges, lastEdges }, p)

def decodeK4A2Raw (data : Array Int) (pos : Nat) : Option (K4A2Raw × Nat) := do
  let (tg, p) ← readNat data pos
  let (q2, p) ← readNat data p
  let (q3, p) ← readNat data p
  let (cx, p) ← readBool data p
  if tg == 0 then
    let (w0, p) ← readInt data p
    some ({ isPsi := false, q2, q3, cXb0 := cx, w0, blkIdx := 0, uT := 0, vT := 0 }, p)
  else if tg == 1 then
    let (bi, p) ← readNat data p
    let (ut, p) ← readNat data p
    let (vt, p) ← readNat data p
    some ({ isPsi := true, q2, q3, cXb0 := cx, w0 := 0, blkIdx := bi, uT := ut, vT := vt }, p)
  else none

def decodeK4Mat2x2 (data : Array Int) (pos : Nat) : Option (Array (Array Int) × Nat) := do
  let (v00, p) ← readInt data pos
  let (v01, p) ← readInt data p
  let (v10, p) ← readInt data p
  let (v11, p) ← readInt data p
  some (#[#[v00, v01], #[v10, v11]], p)

def decodeK4StepTbl (data : Array Int) (pos : Nat) : Option (Array (Array (Array Int)) × Nat) := do
  let (m0, p) ← decodeK4Mat2x2 data pos
  let (m1, p) ← decodeK4Mat2x2 data p
  let (m2, p) ← decodeK4Mat2x2 data p
  some (#[m0, m1, m2], p)

def decodeK4UniqCap (data : Array Int) (pos : Nat) : Option (K4UniqCap × Nat) := do
  let (gCount, p) ← readNat data pos
  let (edgeW, p) ← readArrayAux decodeK4StepTbl data gCount p (Array.emptyWithCapacity gCount)
  some ({ gCount, edgeW }, p)

def decodeK4FacTau (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat × Int) × Nat) := do
  let (cid, p) ← readNat data pos
  let (q3b, p) ← readNat data p
  let (q1b, p) ← readNat data p
  let (tw, p) ← readInt data p
  some ((cid, q3b, q1b, tw), p)

structure K4BundleTail where
  faceBounds : Array Int
  condB : Array K4CondB
  condC : Array K4CondC
  intCoreRows : Array K4IntCoreRow
  psiRaw : Array K4PsiRaw
  a1Edges : Array (Nat × Nat × Int)
  a2Edges : Array K4A2Raw
  a3Edges : Array (Nat × Nat × Int)
  uniqCaps : Array K4UniqCap
  facTaus : Array (Nat × Nat × Nat × Int)
  deriving Inhabited

def decodeK4BundleTail (data : Array Int) (pos : Nat) : Option (K4BundleTail × Nat) := do
  let (faceBounds, p) ← readIntArray data pos
  let (condB, p) ← readArray decodeK4CondB data p
  let (condC, p) ← readArray decodeK4CondC data p
  let (intCoreRows, p) ← readArray decodeK4IntCoreRow data p
  let (psiRaw, p) ← readArray decodeK4PsiRaw data p
  let (a1Edges, p) ← readArray readNatNatInt data p
  let (a2Edges, p) ← readArray decodeK4A2Raw data p
  let (a3Edges, p) ← readArray readNatNatInt data p
  let (uniqCaps, p) ← readArray decodeK4UniqCap data p
  let (facTaus, p) ← readArray decodeK4FacTau data p
  some ({ faceBounds, condB, condC, intCoreRows, psiRaw, a1Edges, a2Edges, a3Edges, uniqCaps, facTaus }, p)

structure K4BundleNums where
  nP : Nat
  nQ : Nat
  nT : Nat
  den : Int
  L : Int
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  M : Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  halfNeg : Int
  deriving Inhabited

def decodeK4BundleNums (data : Array Int) (pos : Nat) : Option (K4BundleNums × Nat) := do
  let (nP, p) ← readNat data pos
  let (nQ, p) ← readNat data p
  let (nT, p) ← readNat data p
  let (den, p) ← readInt data p
  let (L, p) ← readInt data p
  let (A, p) ← readInt data p
  let (Bp, p) ← readInt data p
  let (Cs, p) ← readInt data p
  let (Fd, p) ← readInt data p
  let (Dd, p) ← readInt data p
  let (M, p) ← readInt data p
  let (Leaf, p) ← readInt data p
  let (Me2, p) ← readInt data p
  let (M2, p) ← readInt data p
  let (lamEar, p) ← readInt data p
  let (lamG, p) ← readInt data p
  let (mu2Lo, p) ← readInt data p
  let (mu2Hi, p) ← readInt data p
  let (mu3Lo, p) ← readInt data p
  let (mu3Hi, p) ← readInt data p
  let (halfNeg, p) ← readInt data p
  some ({ nP, nQ, nT, den, L, A, Bp, Cs, Fd, Dd, M, Leaf, Me2, M2, lamEar, lamG, mu2Lo, mu2Hi, mu3Lo, mu3Hi, halfNeg }, p)

structure K4BundleHdr where
  kind : K4Kind
  nTarget : Nat
  B : Nat
  BFull : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  sMin : Nat
  exactS : Bool
  allowS1 : Bool
  maxC2 : Bool
  fLo : Nat
  fHi : Nat
  useN3 : Bool
  useIntCore : Bool
  kOff : Nat
  intCoreLe : Bool
  no00 : Bool
  mTau : Bool
  gThrPrice : Nat
  mOrig : Nat
  deriving Inhabited

def decodeK4BundleHdr (data : Array Int) (pos : Nat) : Option (K4BundleHdr × Nat) := do
  let (kind, p) ← decodeK4Kind data pos
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (BFull, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (e1, p) ← readNat data p
  let (a, p) ← readNat data p
  let (e2, p) ← readNat data p
  let (sMin, p) ← readNat data p
  let (exactS, p) ← readBool data p
  let (allowS1, p) ← readBool data p
  let (maxC2, p) ← readBool data p
  let (fLo, p) ← readNat data p
  let (fHi, p) ← readNat data p
  let (useN3, p) ← readBool data p
  let (useIntCore, p) ← readBool data p
  let (kOff, p) ← readNat data p
  let (intCoreLe, p) ← readBool data p
  let (no00, p) ← readBool data p
  let (mTau, p) ← readBool data p
  let (gThrPrice, p) ← readNat data p
  let (mOrig, p) ← readNat data p
  some ({ kind, nTarget, B, BFull, K, d, e1, a, e2, sMin, exactS, allowS1, maxC2, fLo, fHi, useN3, useIntCore, kOff, intCoreLe, no00, mTau, gThrPrice, mOrig }, p)

def decodeK4BundleSlice (data : Array Int) (pos : Nat) : Option (K4BundleSlice × Nat) := do
  let (hd, p) ← decodeK4BundleHdr data pos
  let (nm, p) ← decodeK4BundleNums data p
  let (dCoreByF, p) ← readIntArray data p
  let (mAlphaList, p) ← readIntArray data p
  let (pTau, p) ← readIntArray data p
  let (X, p) ← readIntArray data p
  let (Y, p) ← readIntArray data p
  let (Z, p) ← readIntArray data p
  let (tl, p) ← decodeK4BundleTail data p
  some ({
    kind := hd.kind, nTarget := hd.nTarget, B := hd.B, BFull := hd.BFull,
    K := hd.K, d := hd.d, e1 := hd.e1, a := hd.a, e2 := hd.e2, sMin := hd.sMin,
    exactS := hd.exactS, allowS1 := hd.allowS1, maxC2 := hd.maxC2,
    fLo := hd.fLo, fHi := hd.fHi, useN3 := hd.useN3, useIntCore := hd.useIntCore,
    kOff := hd.kOff, intCoreLe := hd.intCoreLe, no00 := hd.no00, mTau := hd.mTau,
    gThrPrice := hd.gThrPrice, mOrig := hd.mOrig,
    nP := nm.nP, nQ := nm.nQ, nT := nm.nT, den := nm.den, L := nm.L, A := nm.A,
    Bp := nm.Bp, Cs := nm.Cs, Fd := nm.Fd, Dd := nm.Dd, M := nm.M,
    Leaf := nm.Leaf, Me2 := nm.Me2, M2 := nm.M2, lamEar := nm.lamEar, lamG := nm.lamG,
    mu2Lo := nm.mu2Lo, mu2Hi := nm.mu2Hi, mu3Lo := nm.mu3Lo, mu3Hi := nm.mu3Hi,
    halfNeg := nm.halfNeg,
    dCoreByF, mAlphaList, pTau, X, Y, Z,
    faceBounds := tl.faceBounds, condB := tl.condB, condC := tl.condC,
    intCoreRows := tl.intCoreRows, psiRaw := tl.psiRaw, a1Edges := tl.a1Edges,
    a2Edges := tl.a2Edges, a3Edges := tl.a3Edges, uniqCaps := tl.uniqCaps, facTaus := tl.facTaus
  }, p)

def decodeK4BundleFromArray (data : Array Int) : Option (Array K4BundleSlice) :=
  match readArray decodeK4BundleSlice data 0 with
  | none => none
  | some (sls, pos) => if pos == data.size then some sls else none

def buildK4PsiBlocksAux (s : K4BundleSlice) (pot : K4PotSlice) (gScale : Int)
    (mStride i : Nat) (acc : Array K4PsiBlock) : Option (Array K4PsiBlock) :=
  if h : i < s.psiRaw.size then
    let pr := s.psiRaw[i]
    match reconstructK4PsiBlock s.nT s.halfNeg pot.sent gScale pot.psiMnd (i * mStride)
            pr.firstEdges pr.midEdges pr.lastEdges with
    | none => none
    | some blk =>
      if checkK4PsiBlock blk then
        buildK4PsiBlocksAux s pot gScale mStride (i + 1) (acc.push blk)
      else none
  else some acc
termination_by s.psiRaw.size - i

def checkK4A2PBAux (cert : K4SliceCert) (nQ nPB : Nat) (pi1 : Array Int)
    (halfNeg : Int) (ae : K4A2Raw) (ww : Int) (pb : Nat) : Bool :=
  if pb < nPB then
    let p1v := pi1.getD (pb * nQ + ae.q2) halfNeg
    let ok :=
      if halfNeg < p1v then
        let npb := if cert.useN3 && ae.cXb0 then 1 else 0
        let edge : K4TransEdge := {
          src := (pb * 3 + 1) * nQ + ae.q2,
          dst := (npb * 3 + 2) * nQ + ae.q3,
          kind := .a2Xb0, faceIdxs := #[], bndIdxs := #[], padIdxs := #[],
          piAngleNum := 0, extraConst := ww, cXb0 := ae.cXb0, pbIn := pb == 1 }
        checkK4Edge cert edge
      else true
    if ok then checkK4A2PBAux cert nQ nPB pi1 halfNeg ae ww (pb + 1) else false
  else true
termination_by nPB - pb

def checkK4A2AllAux (cert : K4SliceCert) (nQ nPB : Nat) (pi1 : Array Int)
    (halfNeg : Int) (psiBlks : Array K4PsiBlock) (a2Edges : Array K4A2Raw) (i : Nat) : Bool :=
  if h : i < a2Edges.size then
    let ae := a2Edges[i]
    let ok :=
      if !ae.isPsi then
        checkK4A2PBAux cert nQ nPB pi1 halfNeg ae ae.w0 0
      else if hb : ae.blkIdx < psiBlks.size then
        let blk := psiBlks[ae.blkIdx]
        let dv := matGet blk.matD ae.uT ae.vT blk.halfNeg
        if dv ≤ blk.halfNeg then true
        else checkK4A2PBAux cert nQ nPB pi1 halfNeg ae dv 0
      else false
    if ok then checkK4A2AllAux cert nQ nPB pi1 halfNeg psiBlks a2Edges (i + 1) else false
  else true
termination_by a2Edges.size - i

def checkK4SimpleEdgePBAux (cert : K4SliceCert) (nQ nPB srcLay dstLay : Nat)
    (srcQ dstQ : Nat) (ww : Int) (isA1 : Bool) (pb : Nat) : Bool :=
  if pb < nPB then
    let edge : K4TransEdge := {
      src := (pb * 3 + srcLay) * nQ + srcQ,
      dst := (pb * 3 + dstLay) * nQ + dstQ,
      kind := if isA1 then .a1 else .a3,
      faceIdxs := #[], bndIdxs := #[], padIdxs := #[],
      piAngleNum := 0, extraConst := ww, cXb0 := false, pbIn := false }
    if checkK4Edge cert edge then
      checkK4SimpleEdgePBAux cert nQ nPB srcLay dstLay srcQ dstQ ww isA1 (pb + 1)
    else false
  else true
termination_by nPB - pb

def checkK4Fc6PBAux (cert : K4SliceCert) (nQ nPB nP q3b q1b pL pR : Nat)
    (wTot : Int) (pb : Nat) : Bool :=
  if pb < nPB then
    let edge : K4TransEdge := {
      src := (pb * 3 + 2) * nQ + q3b * nP + pL,
      dst := (pb * 3) * nQ + q1b * nP + pR,
      kind := .a3Ear2 none,
      faceIdxs := #[], bndIdxs := #[], padIdxs := #[],
      piAngleNum := 0, extraConst := wTot, cXb0 := false, pbIn := false }
    if checkK4Edge cert edge then
      checkK4Fc6PBAux cert nQ nPB nP q3b q1b pL pR wTot (pb + 1)
    else false
  else true
termination_by nPB - pb

def checkK4Fc6PortsAux (cert : K4SliceCert) (nQ nPB nP q3b q1b : Nat) (tw halfNeg : Int)
    (dm : Array (Array Int)) (pL pR : Nat) : Bool :=
  if pL < nP then
    if pR < nP then
      let dvm := matGet dm pL pR (halfNeg * 2)
      let ok :=
        if halfNeg < dvm then
          checkK4Fc6PBAux cert nQ nPB nP q3b q1b pL pR (tw + dvm) 0
        else true
      if ok then checkK4Fc6PortsAux cert nQ nPB nP q3b q1b tw halfNeg dm pL (pR + 1)
      else false
    else checkK4Fc6PortsAux cert nQ nPB nP q3b q1b tw halfNeg dm (pL + 1) 0
  else true
termination_by (nP - pL, nP - pR)

def checkK4Fc6TausAux (cert : K4SliceCert) (nQ nPB nP : Nat) (halfNeg : Int)
    (fc6Mats : Array (Array (Array Int))) (facTaus : Array (Nat × Nat × Nat × Int))
    (i : Nat) : Bool :=
  if h : i < facTaus.size then
    let (cid, q3b, q1b, tw) := facTaus[i]
    if hc : cid < fc6Mats.size then
      if checkK4Fc6PortsAux cert nQ nPB nP q3b q1b tw halfNeg fc6Mats[cid] 0 0 then
        checkK4Fc6TausAux cert nQ nPB nP halfNeg fc6Mats facTaus (i + 1)
      else false
    else false
  else true
termination_by facTaus.size - i

/-- Reconstruct & verify one K4 slice straight from decoded `K4BundleSlice` + `K4PotSlice`.
    Runs the exact same header/B0/`B == BFull`, Psi, A2, A3, factored C6, A1, and global budget
    checks as `checkK4Slice` without materializing 24M edges simultaneously. -/
@[noinline] def checkK4BundleSliceWithPot (s : K4BundleSlice) (pot : K4PotSlice) : Bool :=
  let nPB := if s.useN3 then 2 else 1
  if pot.nPB != nPB || pot.nQ != s.nQ || pot.nT != s.nT || pot.nBlk != s.psiRaw.size then
    false
  else
    match expandK4Pi02 pot with
    | none => false
    | some (pi0, pi2) =>
      match computeK4Pi1 nPB s.nQ s.halfNeg pi0 s.a1Edges with
      | none => false
      | some pi1 =>
        let piAll := packPiLayers nPB s.nQ pi0 pi1 pi2
        let gScale := gScaleOfBits pot.gBits
        let mStride := if s.nT > 1 then s.nT * (s.nT - 1) else 0
        match buildK4PsiBlocksAux s pot gScale mStride 0 (Array.emptyWithCapacity s.psiRaw.size) with
        | none => false
        | some psiBlks =>
          let cert : K4SliceCert := {
            kind := s.kind, nTarget := s.nTarget, B := s.B, BFull := s.BFull,
            K := s.K, d := s.d, e1 := s.e1, a := s.a, e2 := s.e2, sMin := s.sMin,
            exactS := s.exactS, allowS1 := s.allowS1, maxC2 := s.maxC2,
            fLo := s.fLo, fHi := s.fHi, useN3 := s.useN3, useIntCore := s.useIntCore,
            kOff := s.kOff, intCoreLe := s.intCoreLe, no00 := s.no00, mTau := s.mTau,
            gThrPrice := s.gThrPrice, mOrig := s.mOrig, exclCoreTuples := [],
            den := s.den, L := s.L, pTau := s.pTau, A := s.A, Bp := s.Bp, Cs := s.Cs,
            Fd := s.Fd, Dd := s.Dd, dCoreByF := s.dCoreByF, M := s.M,
            mAlphaList := s.mAlphaList, Leaf := s.Leaf, Me2 := s.Me2, M2 := s.M2,
            lamEar := s.lamEar, lamG := s.lamG, mu2Lo := s.mu2Lo, mu2Hi := s.mu2Hi,
            mu3Lo := s.mu3Lo, mu3Hi := s.mu3Hi, X := s.X, Y := s.Y, Z := s.Z,
            faceBounds := s.faceBounds, bndBounds := #[], padBounds := #[],
            condB := s.condB, condC := s.condC, intCoreRows := s.intCoreRows,
            psiBlocks := psiBlks, fc6Certs := #[], piPotentials := piAll, edges := #[] }
          let fc6Mats := s.uniqCaps.map fun uc => evalK4Fc6OutMax uc.gCount s.e1 s.e2 s.halfNeg uc.edgeW
          checkK4Slice cert &&
          checkK4A2AllAux cert s.nQ nPB pi1 s.halfNeg psiBlks s.a2Edges 0 &&
          allArray s.a3Edges (fun (q3, q1n, ww) =>
            checkK4SimpleEdgePBAux cert s.nQ nPB 2 0 q3 q1n ww false 0) &&
          checkK4Fc6TausAux cert s.nQ nPB s.nP s.halfNeg fc6Mats s.facTaus 0 &&
          allArray s.a1Edges (fun (q1, q2, ww) =>
            checkK4SimpleEdgePBAux cert s.nQ nPB 0 1 q1 q2 ww true 0)

@[noinline] def checkK4BundleWithPot (bunData potData : Array Int) : Bool :=
  match decodeK4BundleFromArray bunData, decodeK4Pot potData with
  | some sls, some pots =>
    sls.size == pots.size &&
    allIdx sls.size fun i => checkK4BundleSliceWithPot (sls.getD i default) (pots.getD i default)
  | _, _ => false


/-! ### Pure-`Init` Online K4 Graph Expansion & Zero-Materialization Streaming Verifier

Reconstructs the exact macro-flow automaton (`A1`, `A2`, `A2_psi`, `A3`, `A3_ear`, `A3_ear2`
both factored and unfactored, `cond_B`, `cond_C`, `int_core_by_f`, `m_alphas`, and donor
price-table index maps) directly from the compact bundle parameters and quantized `(Pi, Psi)`
potentials, streaming every inequality directly against `Pi` without materializing edge lists.
-/

namespace Online

/-! #### 1. Canonical ASCII-Ordered Tag Ranks -/

def t2L : Nat := 0
def t2R : Nat := 1
def tD : Nat := 2
def tDD : Nat := 3
def tDDD : Nat := 4
def tDSS : Nat := 5
def tDi : Nat := 6
def tO3 : Nat := 7
def tO4 : Nat := 8
def tO5 : Nat := 9
def tOO : Nat := 10
def tOO_ADJ : Nat := 11
def tOO_CUT : Nat := 12
def tOO_CUT2 : Nat := 13
def tOO_LAD : Nat := 14
def tO_LA : Nat := 15
def tO_LD : Nat := 16
def tPAD : Nat := 17
def tS : Nat := 18
def tSD : Nat := 19
def tSDD : Nat := 20
def tSD_0 : Nat := 21
def tSD_L : Nat := 22
def tSD_LP : Nat := 23
def tSD_M : Nat := 24
def tSD_R : Nat := 25
def tSOO : Nat := 26
def tSO_EAR2_M0 : Nat := 27
def tSO_EAR2_MIN : Nat := 28
def tSO_EAR2_ML : Nat := 29
def tSO_EAR2_MR : Nat := 30
def tSO_EAR2_TIN : Nat := 31
def tSO_EAR2_TL : Nat := 32
def tSO_EAR2_TR : Nat := 33
def tSO_EAR_IN : Nat := 34
def tSO_EAR_TL : Nat := 35
def tSO_EAR_TR : Nat := 36
def tSO_L : Nat := 37
def tSO_LP_A : Nat := 38
def tSO_LP_D : Nat := 39
def tSO_R : Nat := 40
def tSO_in : Nat := 41
def tSO_ss : Nat := 42
def tSS : Nat := 43
def tSSO : Nat := 44
def tSSS : Nat := 45
def tSS_EAR2_1M : Nat := 46
def tSS_EAR2_1T : Nat := 47
def tSS_EAR2_M2 : Nat := 48
def tSS_EAR2_MID : Nat := 49
def tSS_EAR2_MT : Nat := 50
def tSS_EAR2_MW : Nat := 51
def tSS_EAR2_ROOT : Nat := 52
def tSS_EAR2_T2 : Nat := 53
def tSS_EAR2_TM : Nat := 54
def tSS_EAR2_TW : Nat := 55
def tSS_EAR_L : Nat := 56
def tSS_EAR_R : Nat := 57
def tSS_EAR_ROOT : Nat := 58
def tSS_LP : Nat := 59
def tSS_p2 : Nat := 60
def tS_EAR : Nat := 61
def tS_EAR2_M : Nat := 62
def tS_EAR2_T : Nat := 63
def tS_LP : Nat := 64
def tFirst : Nat := 65
def tLast : Nat := 66
def tMid : Nat := 67

/-! #### 2. Structured Keys, Exact Tuple Comparison, & Pure-`Init` Open-Addressing Hash Map -/

structure VKey where
  tag : Nat
  arity : Nat
  a0 : Nat := 0
  a1 : Nat := 0
  deriving DecidableEq, BEq, Hashable, Inhabited

@[inline] def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

@[inline] def cmpInt (a b : Int) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

@[inline] def cmpThen (o1 o2 : Ordering) : Ordering :=
  match o1 with | .eq => o2 | _ => o1

def cmpVKey (x y : VKey) : Ordering :=
  cmpThen (cmpNat x.tag y.tag) <|
  if x.arity == 0 || y.arity == 0 then cmpNat x.arity y.arity
  else cmpThen (cmpNat x.a0 y.a0) <|
    if x.arity == 1 || y.arity == 1 then cmpNat x.arity y.arity
    else cmpThen (cmpNat x.a1 y.a1) (cmpNat x.arity y.arity)

@[inline] def mkV0 (tag : Nat) : VKey := ⟨tag, 0, 0, 0⟩
@[inline] def mkV1 (tag a0 : Nat) : VKey := ⟨tag, 1, a0, 0⟩
@[inline] def mkV2 (tag a0 a1 : Nat) : VKey := ⟨tag, 2, a0, a1⟩

@[inline] def isOVertTag (tag : Nat) : Bool :=
  tag == tO3 || tag == tO4 || tag == tO5 || tag == tO_LA || tag == tO_LD

@[inline] def isOOTag (tag : Nat) : Bool :=
  tag == tOO || tag == tOO_CUT || tag == tOO_CUT2 || tag == tOO_ADJ

inductive EAtom where
  | int (v : Int)
  | tag (t : Nat)
  | vtx (v : VKey)
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpEAtom : EAtom → EAtom → Ordering
  | .int a, .int b => cmpInt a b
  | .tag a, .tag b => cmpNat a b
  | .vtx a, .vtx b => cmpVKey a b
  | .int _, _ => .lt
  | .tag _, .vtx _ => .lt
  | _, _ => .gt

def cmpOptAtom : Option EAtom → Option EAtom → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => cmpEAtom a b

structure EKey where
  tag : Nat
  a0 : Option EAtom := none
  a1 : Option EAtom := none
  a2 : Option EAtom := none
  a3 : Option EAtom := none
  a4 : Option EAtom := none
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpEKey (x y : EKey) : Ordering :=
  cmpThen (cmpNat x.tag y.tag) <|
  cmpThen (cmpOptAtom x.a0 y.a0) <|
  cmpThen (cmpOptAtom x.a1 y.a1) <|
  cmpThen (cmpOptAtom x.a2 y.a2) <|
  cmpThen (cmpOptAtom x.a3 y.a3) (cmpOptAtom x.a4 y.a4)

@[inline] def mkE0 (tag : Nat) : EKey := ⟨tag, none, none, none, none, none⟩
@[inline] def mkE1 (tag : Nat) (a0 : EAtom) : EKey := ⟨tag, some a0, none, none, none, none⟩
@[inline] def mkE2 (tag : Nat) (a0 a1 : EAtom) : EKey := ⟨tag, some a0, some a1, none, none, none⟩
@[inline] def mkE3 (tag : Nat) (a0 a1 a2 : EAtom) : EKey := ⟨tag, some a0, some a1, some a2, none, none⟩
@[inline] def mkE4 (tag : Nat) (a0 a1 a2 a3 : EAtom) : EKey := ⟨tag, some a0, some a1, some a2, some a3, none⟩
@[inline] def mkE5 (tag : Nat) (a0 a1 a2 a3 a4 : EAtom) : EKey := ⟨tag, some a0, some a1, some a2, some a3, some a4⟩

structure FCorner where
  v : VKey
  e : Option EKey
  sgn : Int
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpOptEKey : Option EKey → Option EKey → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => cmpEKey a b

def cmpFCorner (x y : FCorner) : Ordering :=
  cmpThen (cmpVKey x.v y.v) <|
  cmpThen (cmpOptEKey x.e y.e) (cmpInt x.sgn y.sgn)

structure FKey where
  tag : Nat
  c0 : FCorner
  c1 : FCorner
  c2 : FCorner
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpFKey (x y : FKey) : Ordering :=
  cmpThen (cmpNat x.tag y.tag) <|
  cmpThen (cmpFCorner x.c0 y.c0) <|
  cmpThen (cmpFCorner x.c1 y.c1) (cmpFCorner x.c2 y.c2)

@[inline] def canonFKey (tag : Nat) (a b c : FCorner) : FKey :=
  let (x, y) := if cmpFCorner b a == .lt then (b, a) else (a, b)
  let (y, z) := if cmpFCorner c y == .lt then (c, y) else (y, c)
  let (x, y) := if cmpFCorner y x == .lt then (y, x) else (x, y)
  ⟨tag, x, y, z⟩

structure BBase where
  ou : VKey
  ov : VKey
  ek : EKey
  hasLeaf : Bool := false
  isLeaf : Nat := 0
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpBBase (x y : BBase) : Ordering :=
  cmpThen (cmpVKey x.ou y.ou) <|
  cmpThen (cmpVKey x.ov y.ov) <|
  cmpThen (cmpEKey x.ek y.ek) <|
  if x.hasLeaf && y.hasLeaf then cmpNat x.isLeaf y.isLeaf
  else if x.hasLeaf then .gt
  else if y.hasLeaf then .lt
  else .eq

structure BSpec where
  bs : BBase
  ck : Nat
  ci : Int
  cj : Int
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpBSpec (x y : BSpec) : Ordering :=
  cmpThen (cmpBBase x.bs y.bs) <|
  cmpThen (cmpNat x.ck y.ck) <|
  cmpThen (cmpInt x.ci y.ci) (cmpInt x.cj y.cj)

structure FastMap (K : Type) where
  keys : Array (Option K)
  vals : Array Int
  mask : Nat
  count : Nat

def nextPow2Aux : Nat → Nat → Nat → Nat
  | 0, _, cur => cur
  | fuel + 1, target, cur => if target ≤ cur then cur else nextPow2Aux fuel target (cur * 2)

@[inline] def nextPow2 (target : Nat) : Nat :=
  let t := if target < 8 then 8 else target
  nextPow2Aux 64 t 8

def FastMap.empty {K : Type} (expected : Nat) : FastMap K :=
  let cap := nextPow2 (expected * 2 + 8)
  { keys := Array.replicate cap none, vals := Array.replicate cap 0, mask := cap - 1, count := 0 }

@[inline] def probeSlotAux {K : Type} [BEq K] (keys : Array (Option K)) (mask : Nat) (k : K) :
    Nat → Nat → Nat
  | 0, slot => slot
  | fuel + 1, slot =>
    match keys.getD slot none with
    | none => slot
    | some k' =>
      if k' == k then slot
      else probeSlotAux keys mask k fuel ((slot + 1) &&& mask)

@[inline] def FastMap.getOpt {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) : Option Int :=
  let slot0 := (hash k).toNat &&& m.mask
  let slot := probeSlotAux m.keys m.mask k m.keys.size slot0
  match m.keys.getD slot none with
  | none => none
  | some _ => some (m.vals.getD slot 0)

@[inline] def FastMap.contains {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) : Bool :=
  (m.getOpt k).isSome

def FastMap.insertRaw {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) (v : Int) : FastMap K :=
  let slot0 := (hash k).toNat &&& m.mask
  let slot := probeSlotAux m.keys m.mask k m.keys.size slot0
  match m.keys.getD slot none with
  | none =>
    { m with keys := m.keys.set! slot (some k), vals := m.vals.set! slot v, count := m.count + 1 }
  | some _ =>
    { m with vals := m.vals.set! slot v }

def FastMap.rehash {K : Type} [BEq K] [Hashable K] (m : FastMap K) (newCap : Nat) : FastMap K :=
  let init : FastMap K := {
    keys := Array.replicate newCap none, vals := Array.replicate newCap 0,
    mask := newCap - 1, count := 0 }
  let rec go (i : Nat) (acc : FastMap K) : FastMap K :=
    if h : i < m.keys.size then
      match m.keys[i] with
      | none => go (i + 1) acc
      | some k => go (i + 1) (acc.insertRaw k (m.vals.getD i 0))
    else acc
  termination_by m.keys.size - i
  go 0 init

def FastMap.insert {K : Type} [BEq K] [Hashable K] (m : FastMap K) (k : K) (v : Int) : FastMap K :=
  let m' := if (m.count + 1) * 2 > m.keys.size then m.rehash (m.keys.size * 2) else m
  m'.insertRaw k v

structure FastSet (K : Type) where
  map : FastMap K
  items : Array K

def FastSet.empty {K : Type} (expected : Nat) : FastSet K :=
  { map := FastMap.empty expected, items := Array.emptyWithCapacity expected }

def FastSet.add {K : Type} [BEq K] [Hashable K] (s : FastSet K) (k : K) : FastSet K :=
  let m := if (s.map.count + 1) * 2 > s.map.keys.size then s.map.rehash (s.map.keys.size * 2) else s.map
  let slot0 := (hash k).toNat &&& m.mask
  let slot := probeSlotAux m.keys m.mask k m.keys.size slot0
  match m.keys.getD slot none with
  | some _ => { s with map := m }
  | none =>
    { map := { m with keys := m.keys.set! slot (some k), count := m.count + 1 }
      items := s.items.push k }

def FastSet.toSorted {K : Type} (s : FastSet K) (cmp : K → K → Ordering) : Array K :=
  s.items.mergeSort (fun a b => cmp a b == .lt)

def buildSortedMap {K : Type} [BEq K] [Hashable K] [Inhabited K] (sortedKeys : Array K) (vals : Array Int) : Option (FastMap K) :=
  if sortedKeys.size != vals.size || !(sortedKeys.size < 2 ^ 65) then none
  else
    let m0 : FastMap K := FastMap.empty sortedKeys.size
    let m := (List.range sortedKeys.size).foldl (init := m0) fun acc i =>
      acc.insertRaw (sortedKeys.getD i default) (vals.getD i 0)
    some m

/-! #### 3. Nested-List Integer Tree Decoder (`CS.flatten_json_int_tree`) -/

inductive JVal where
  | num (v : Int)
  | arr (xs : Array JVal)
  deriving Inhabited

def parseJValFuel (a : Array Int) : Nat → Nat → Option (JVal × Nat)
  | 0, _ => none
  | fuel + 1, pos =>
    if h : pos < a.size then
      let tg := a[pos]
      if tg == 0 then
        if h2 : pos + 1 < a.size then some (.num a[pos + 1], pos + 2) else none
      else if tg < 0 then none
      else
        let ln := (tg - 1).toNat
        parseJArrFuel a fuel ln (pos + 1) (Array.emptyWithCapacity ln)
    else none
where
  parseJArrFuel (a : Array Int) (fuel : Nat) : Nat → Nat → Array JVal → Option (JVal × Nat)
    | 0, pos, acc => some (.arr acc, pos)
    | rem + 1, pos, acc =>
      match fuel with
      | 0 => none
      | f + 1 =>
        match parseJValFuel a f pos with
        | none => none
        | some (jv, pos') => parseJArrFuel a f rem pos' (acc.push jv)

def jAsInt : JVal → Option Int
  | .num v => some v
  | _ => none

def jAsNat (jv : JVal) : Option Nat :=
  match jAsInt jv with
  | some v => if 0 ≤ v then some v.toNat else none
  | none => none

def jAsArr : JVal → Option (Array JVal)
  | .arr xs => some xs
  | _ => none

def jAsIntArr (jv : JVal) : Option (Array Int) := do
  let xs ← jAsArr jv
  xs.mapM jAsInt

def jAsNatArr (jv : JVal) : Option (Array Nat) := do
  let xs ← jAsArr jv
  xs.mapM jAsNat

structure K4DonorSpec where
  ptMode : Nat
  B : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  gMax : Nat
  gLpMax : Nat
  s1gMax : Nat
  degCap : Nat
  fHi : Nat
  degDMin : Nat
  degDMax : Nat
  maxD4 : Int
  twoD4AdjGe8 : Nat
  maxC2 : Nat
  maxMp : Nat
  etp : Nat
  ees : Nat
  e2tp : Nat
  e2es : Nat
  useIc : Nat
  kOff : Int
  icLe : Nat
  ooCutSep : Nat
  no00 : Nat
  mTauMode : Nat
  gThrPrice : Nat
  factoredC6 : Nat
  allowS1 : Nat
  L : Int
  cp : Int
  pArr : Array Int
  lxArr : Array Int
  leArr : Array Int
  p1Arr : Array Int
  p2Arr : Array Int
  deriving Inhabited

structure K4RawSlice where
  pid : Nat
  B : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  gMax : Nat
  gLpMax : Nat
  s1gMax : Nat
  degCap : Nat
  degDMin : Nat
  degDMax : Nat
  maxD4 : Int
  twoD4AdjGe8 : Nat
  reg : Nat
  allowS1 : Nat
  sMin : Nat
  exactS : Nat
  maxC2 : Nat
  maxMp : Nat
  exactC2 : Nat
  fLo : Nat
  fHi : Nat
  brGuard : Nat
  useN3 : Nat
  etp : Nat
  ees : Nat
  e2tp : Nat
  e2es : Nat
  useIc : Nat
  kOff : Int
  icLe : Nat
  ooCutSep : Nat
  no00 : Nat
  mTauMode : Nat
  gThrPrice : Nat
  factoredC6 : Nat
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  dCoreArr : Array Int
  M : Int
  mAlphaArr : Array Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  nu : Int
  X : Array Int
  Y : Array Int
  Z : Array Int
  exclCore : Array (Array Nat)
  deriving Inhabited

structure K4RawBundle where
  kind : Nat
  nTarget : Nat
  uNum : Int
  uDen : Int
  den : Int
  denF : Int
  donors : Array K4DonorSpec
  slices : Array K4RawSlice
  deriving Inhabited

def decodeDonorSpec (jv : JVal) : Option K4DonorSpec := do
  let xs ← jAsArr jv
  if xs.size < 10 then none else
  let ptMode ← jAsNat xs[0]!
  let ds ← jAsIntArr xs[1]!
  if ds.size != 30 then none else
  let L ← jAsInt xs[2]!
  let cp ← jAsInt xs[3]!
  let pArr ← jAsIntArr xs[5]!
  let lxArr ← jAsIntArr xs[6]!
  let leArr ← jAsIntArr xs[7]!
  let p1Arr ← jAsIntArr xs[8]!
  let p2Arr ← jAsIntArr xs[9]!
  some {
    ptMode,
    B := ds[0]!.toNat, K := ds[1]!.toNat, d := ds[2]!.toNat, e1 := ds[3]!.toNat,
    a := ds[4]!.toNat, e2 := ds[5]!.toNat, gMax := ds[6]!.toNat, gLpMax := ds[7]!.toNat,
    s1gMax := ds[8]!.toNat, degCap := ds[9]!.toNat, fHi := ds[10]!.toNat,
    degDMin := ds[11]!.toNat, degDMax := ds[12]!.toNat, maxD4 := ds[13]!,
    twoD4AdjGe8 := ds[14]!.toNat, maxC2 := ds[15]!.toNat, maxMp := ds[16]!.toNat,
    etp := ds[17]!.toNat, ees := ds[18]!.toNat, e2tp := ds[19]!.toNat, e2es := ds[20]!.toNat,
    useIc := ds[21]!.toNat, kOff := ds[22]!, icLe := ds[23]!.toNat,
    ooCutSep := ds[24]!.toNat, no00 := ds[25]!.toNat, mTauMode := ds[26]!.toNat,
    gThrPrice := ds[27]!.toNat, factoredC6 := ds[28]!.toNat, allowS1 := ds[29]!.toNat,
    L, cp, pArr, lxArr, leArr, p1Arr, p2Arr
  }

def decodeRawSlice (kind : Nat) (jv : JVal) : Option K4RawSlice := do
  let xs ← jAsArr jv
  if xs.size < 39 then none else
  let exclCore ←
    if kind == 102 then
      if xs.size < 40 then none else
      let ec ← jAsArr xs[39]!
      ec.mapM jAsNatArr
    else some #[]
  let fl ← jAsArr xs[38]!
  if fl.size != 21 then none else
  let dCoreArr ← jAsIntArr fl[5]!
  let mAlphaArr ← jAsIntArr fl[7]!
  let X ← jAsIntArr fl[18]!
  let Y ← jAsIntArr fl[19]!
  let Z ← jAsIntArr fl[20]!
  some {
    pid := (← jAsNat xs[0]!), B := (← jAsNat xs[1]!), K := (← jAsNat xs[2]!), d := (← jAsNat xs[3]!),
    e1 := (← jAsNat xs[4]!), a := (← jAsNat xs[5]!), e2 := (← jAsNat xs[6]!),
    gMax := (← jAsNat xs[7]!), gLpMax := (← jAsNat xs[8]!), s1gMax := (← jAsNat xs[9]!),
    degCap := (← jAsNat xs[10]!), degDMin := (← jAsNat xs[11]!), degDMax := (← jAsNat xs[12]!),
    maxD4 := (← jAsInt xs[13]!), twoD4AdjGe8 := (← jAsNat xs[14]!),
    reg := (← jAsNat xs[15]!), allowS1 := (← jAsNat xs[16]!), sMin := (← jAsNat xs[17]!),
    exactS := (← jAsNat xs[18]!), maxC2 := (← jAsNat xs[19]!), maxMp := (← jAsNat xs[20]!),
    exactC2 := (← jAsNat xs[21]!), fLo := (← jAsNat xs[22]!), fHi := (← jAsNat xs[23]!),
    brGuard := (← jAsNat xs[24]!), useN3 := (← jAsNat xs[25]!),
    etp := (← jAsNat xs[26]!), ees := (← jAsNat xs[27]!), e2tp := (← jAsNat xs[28]!), e2es := (← jAsNat xs[29]!),
    useIc := (← jAsNat xs[30]!), kOff := (← jAsInt xs[31]!), icLe := (← jAsNat xs[32]!),
    ooCutSep := (← jAsNat xs[33]!), no00 := (← jAsNat xs[34]!), mTauMode := (← jAsNat xs[35]!),
    gThrPrice := (← jAsNat xs[36]!), factoredC6 := (← jAsNat xs[37]!),
    A := (← jAsInt fl[0]!), Bp := (← jAsInt fl[1]!), Cs := (← jAsInt fl[2]!),
    Fd := (← jAsInt fl[3]!), Dd := (← jAsInt fl[4]!), dCoreArr,
    M := (← jAsInt fl[6]!), mAlphaArr, Leaf := (← jAsInt fl[8]!),
    Me2 := (← jAsInt fl[9]!), M2 := (← jAsInt fl[10]!),
    lamEar := (← jAsInt fl[11]!), lamG := (← jAsInt fl[12]!),
    mu2Lo := (← jAsInt fl[13]!), mu2Hi := (← jAsInt fl[14]!),
    mu3Lo := (← jAsInt fl[15]!), mu3Hi := (← jAsInt fl[16]!),
    nu := (← jAsInt fl[17]!), X, Y, Z, exclCore
  }

def decodeK4RawBundle (data : Array Int) : Option K4RawBundle := do
  let (jv, pos) ← parseJValFuel data (data.size + 1) 0
  if pos != data.size then none else
  let xs ← jAsArr jv
  if xs.size != 8 then none else
  let kind ← jAsNat xs[0]!
  let nTarget ← jAsNat xs[1]!
  let uNum ← jAsInt xs[2]!
  let uDen ← jAsInt xs[3]!
  let den ← jAsInt xs[4]!
  let denF ← jAsInt xs[5]!
  let ptsJ ← jAsArr xs[6]!
  let slsJ ← jAsArr xs[7]!
  let donors ← ptsJ.mapM decodeDonorSpec
  let slices ← slsJ.mapM (decodeRawSlice kind)
  some { kind, nTarget, uNum, uDen, den, denF, donors, slices }

structure K4CostSlice where
  fRaw : Array Int
  bRaw : Array Int
  deriving Inhabited

def decodeK4CostBundle (data : Array Int) : Option (Array K4CostSlice) := do
  let (ns, p0) ← readNat data 0
  let rec go : Nat → Nat → Array K4CostSlice → Option (Array K4CostSlice)
    | 0, p, acc => if p == data.size then some acc else none
    | rem + 1, p, acc => do
      let (fRaw, p1) ← readIntArray data p
      let (bRaw, p2) ← readIntArray data p1
      go rem p2 (acc.push ⟨fRaw, bRaw⟩)
  go ns p0 (Array.emptyWithCapacity ns)

/-! #### 4. Automaton Parameters & Shared Label Helpers -/

structure AutoParams where
  B : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  gMax : Nat
  gLpMax : Nat
  s1gMax : Nat
  degCap : Nat
  reg : Nat
  allowS1 : Nat
  fLo : Nat
  fHi : Nat
  degDMin : Nat
  degDMax : Nat
  maxD4 : Int
  twoD4AdjGe8 : Nat
  maxC2 : Nat
  maxMp : Nat
  etp : Nat
  ees : Nat
  e2tp : Nat
  e2es : Nat
  useIc : Nat
  kOff : Int
  icLe : Nat
  ooCutSep : Nat
  no00 : Nat
  mTauMode : Nat
  gThrPrice : Nat
  factoredC6 : Nat
  exclCore : Array (Array Nat)
  pruneD1 : Bool
  deriving Inhabited

structure DPState where
  isLp : Bool
  xb : Nat
  g : Nat
  gL : Nat
  gR : Nat
  deriving DecidableEq, BEq, Hashable, Inhabited

@[inline] def DPState.sv (s : DPState) : VKey :=
  if s.isLp then mkV1 tS_LP (min s.xb 1)
  else mkV2 tS (min s.xb 1) (min s.g 2)

@[inline] def DPState.svStd (s : DPState) : VKey :=
  mkV2 tS (min s.xb 1) s.g

@[inline] def DPState.gbL (s : DPState) : Nat :=
  if s.isLp then (if s.gL == 0 then 3 else 1)
  else (if s.g == 0 then 0 else 1)

@[inline] def DPState.gbR (s : DPState) : Nat :=
  if s.isLp then (if s.gR == 0 then 3 else 1)
  else (if s.g == 0 then 0 else 1)

@[inline] def DPState.gbStd (s : DPState) : Nat := min s.g 2

@[inline] def oSharedLp (gbL gbR : Nat) : VKey :=
  if gbL == 0 || gbR == 0 then mkV0 tO5
  else if gbR == 3 then mkV0 tO_LA
  else if gbL == 3 then mkV0 tO_LD
  else mkV0 tO4

@[inline] def oSharedStd (gbL gbR : Nat) : VKey :=
  if gbL == 0 || gbR == 0 then mkV0 tO5
  else mkV2 tO4 (if gbL ≥ 2 then 1 else 0) (if gbR ≥ 2 then 1 else 0)

@[inline] def o3Std (g pos : Nat) : VKey :=
  if g == 2 then mkV2 tO3 2 0
  else mkV2 tO3 g (if pos == 0 then 0 else if pos == g - 2 then 2 else 1)

@[inline] def ssKeyStd (s1 s2 : DPState) : EKey :=
  mkE2 tSS (.int (min s1.xb 1)) (.int (min s2.xb 1))

@[inline] def ssKeyLp (s1 s2 : DPState) : EKey :=
  if s1.isLp || s2.isLp then
    mkE2 tSS_LP (.int (if s1.isLp then 1 else 0)) (.int (if s2.isLp then 1 else 0))
  else mkE0 tSS

@[inline] def sdKeyStd (tag : Nat) (tau : VKey) : EKey := mkE1 tag (.vtx tau)
@[inline] def sdKeyLp (s : DPState) (tau : VKey) : EKey :=
  mkE1 (if s.isLp then tSD_LP else tSD) (.vtx tau)

@[inline] def soKeyStd (tag : Nat) (g : Nat) (ol : VKey) : EKey :=
  mkE2 tag (.int g) (.vtx ol)

@[inline] def soKeyLp (s : DPState) (isRight : Bool) (ol : VKey) : EKey :=
  let tg :=
    if s.isLp then
      if !isRight then (if s.gL == 0 then tSO_LP_A else tSO_L)
      else (if s.gR == 0 then tSO_LP_D else tSO_R)
    else if s.g == 0 then tSO_ss
    else if isRight then tSO_R else tSO_L
  mkE1 tg (.vtx ol)

@[inline] def mkOO (oa ob : VKey) : EKey := mkE2 tOO (.vtx oa) (.vtx ob)
@[inline] def mkOOLad (oa ob : VKey) : EKey := mkE2 tOO_LAD (.vtx oa) (.vtx ob)

@[inline] def newOOEk (old : EKey) (ck ooCutSep : Nat) (ci cj : Int) : EKey :=
  if ooCutSep == 0 || old.tag != tOO then old
  else if ck == 1 then { old with tag := tOO_CUT }
  else if ck == 2 then { old with tag := tOO_CUT2 }
  else if ooCutSep ≥ 2 && (ci != 0 || cj != 0) then { old with tag := tOO_ADJ }
  else old

def renameOOInSOO (fk : FKey) (old newE : EKey) : FKey :=
  let rc (c : FCorner) : FCorner :=
    if c.e == some old then { c with e := some newE } else c
  canonFKey tSOO (rc fk.c0) (rc fk.c1) (rc fk.c2)

/-! #### 5. Pattern Expansion & `O(d)` Graph Catalog (`K2, K3, P3, P4, K13, TriTail, K4e`) -/

structure CutPat where
  pL : Nat × Nat
  pR : Nat × Nat
  nc1 : Nat
  nc2 : Nat
  specs : Array (Nat × Int × Int)  -- (cutKind, ciSgn, cjSgn) per edge in fan
  deriving Inhabited

def buildCutSpecs (bits : Array Nat) (kinds : Array Nat) (bPrev bNext : Nat) : Array (Nat × Int × Int) :=
  let g := kinds.size
  Array.ofFn fun i : Fin g =>
    let bp : Int := Int.ofNat (if i.val == 0 then bPrev else bits.getD (i.val - 1) 0)
    let be : Int := Int.ofNat (bits.getD i.val 0)
    let bn : Int := Int.ofNat (if i.val + 1 == g then bNext else bits.getD (i.val + 1) 0)
    (kinds.getD i.val 0, be - bp, be - bn)

def expandNormPatsAux (g e1 e2 : Nat) (singleMode pureLeaf : Bool) (idx c1 c2 : Nat)
    (chosen : Array Nat) (acc : Array CutPat) : Array CutPat :=
  if idx < g then
    let acc0 := expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) c1 c2 (chosen.push 0) acc
    let acc1 :=
      if !pureLeaf && c1 < e1 then
        expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) (c1 + 1) c2 (chosen.push 1) acc0
      else acc0
    if !pureLeaf && c2 < e2 then
      expandNormPatsAux g e1 e2 singleMode pureLeaf (idx + 1) c1 (c2 + 1) (chosen.push 2) acc1
    else acc1
  else
    let bits := chosen.map fun k => if k > 0 then 1 else 0
    let b0 := bits.getD 0 0
    let bl := bits.getD (g - 1) 0
    let cTot := c1 + c2
    let bpVals := #[0, 1]
    bpVals.foldl (init := acc) fun acc1 bp =>
      if singleMode && bp == 1 && 1 ≤ cTot then acc1
      else
        bpVals.foldl (init := acc1) fun acc2 bn =>
          if singleMode && bn == 1 && (bp == 1 || 1 ≤ cTot) then acc2
          else if singleMode && ((bp == 1 && b0 == 1) || (bl == 1 && bn == 1)) then acc2
          else
            acc2.push ⟨(bp, b0), (bl, bn), c1, c2, buildCutSpecs bits chosen bp bn⟩
termination_by g - idx

def getPairs (e1 e2 a : Nat) : Array (Nat × Nat) :=
  if e1 == 0 && e2 == 0 then
    if a == 1 then #[(0, 0), (0, 1), (1, 0)] else #[(0, 0)]
  else if e1 + e2 == 1 then
    if a == 1 then #[(0, 0), (0, 1), (1, 0), (1, 1)] else #[(0, 0), (0, 1), (1, 0)]
  else #[(0, 0), (0, 1), (1, 0), (1, 1)]

def pairIdxOf (pairs : Array (Nat × Nat)) (p : Nat × Nat) : Nat :=
  let rec go (i : Nat) : Nat :=
    if h : i < pairs.size then if pairs[i] == p then i else go (i + 1)
    else 0
  go 0

def expandNormPats (g e1 e2 a : Nat) : Array CutPat :=
  let pairs := getPairs e1 e2 a
  if g == 0 then
    let validP := if e1 + e2 == 1 && a == 0 then #[(0, 0), (0, 1), (1, 0)] else pairs
    validP.map fun p => ⟨p, p, 0, 0, #[]⟩
  else if e1 == 0 && e2 == 0 && a == 0 then
    #[⟨(0, 0), (0, 0), 0, 0, Array.replicate g (0, 0, 0)⟩]
  else
    let singleMode := (e1 + e2 == 1 && a == 0)
    let pureLeaf := (e1 == 0 && e2 == 0)
    expandNormPatsAux g e1 e2 singleMode pureLeaf 0 0 0 #[] #[]

def expandLpPatsAux (gL gR e1 e2 : Nat) (idx c1 c2 : Nat) (chosen : Array Nat)
    (acc : Array CutPat) : Array CutPat :=
  if idx < gL + gR then
    let acc0 := expandLpPatsAux gL gR e1 e2 (idx + 1) c1 c2 (chosen.push 0) acc
    let acc1 :=
      if c1 < e1 then expandLpPatsAux gL gR e1 e2 (idx + 1) (c1 + 1) c2 (chosen.push 1) acc0
      else acc0
    if c2 < e2 then expandLpPatsAux gL gR e1 e2 (idx + 1) c1 (c2 + 1) (chosen.push 2) acc1
    else acc1
  else
    let lCh := chosen.extract 0 gL
    let rCh := chosen.extract gL (gL + gR)
    let allK := (lCh.push 1) ++ rCh
    let allBitsMid := allK.map fun k => if k > 0 then 1 else 0
    let b0 := allBitsMid.getD 0 1
    let bl := allBitsMid.getD (allBitsMid.size - 1) 1
    let validB := if e1 + e2 ≥ 1 then #[0, 1] else #[0]
    validB.foldl (init := acc) fun acc1 bp =>
      validB.foldl (init := acc1) fun acc2 bn =>
        acc2.push ⟨(bp, b0), (bl, bn), c1, c2, buildCutSpecs allBitsMid allK bp bn⟩
termination_by gL + gR - idx

def expandLpPats (gL gR e1 e2 : Nat) : Array CutPat :=
  if e1 == 0 && e2 == 0 && gL == 0 && gR == 0 then
    #[⟨(0, 1), (1, 0), 0, 0, #[(1, 1, 1)]⟩]
  else
    expandLpPatsAux gL gR e1 e2 0 0 0 #[] #[]

structure OPGraph where
  d : Nat
  bVec : Array Nat
  jVec : Array Nat
  ddd : Array (Nat × Nat × Nat)
  adj : Array (Array Nat)
  auts : Array (Array Nat)
  deriving Inhabited

def opCatalog (d : Nat) : Array OPGraph :=
  match d with
  | 2 => #[
      { d := 2, bVec := #[1, 1], jVec := #[0, 0], ddd := #[],
        adj := #[#[1], #[0]], auts := #[#[0, 1], #[1, 0]] }
    ]
  | 3 => #[
      { d := 3, bVec := #[1, 1, 1], jVec := #[1, 1, 1], ddd := #[(0, 1, 2)],
        adj := #[#[1, 2], #[0, 2], #[0, 1]],
        auts := #[#[0, 1, 2], #[0, 2, 1], #[1, 0, 2], #[1, 2, 0], #[2, 0, 1], #[2, 1, 0]] },
      { d := 3, bVec := #[1, 2, 1], jVec := #[0, 0, 0], ddd := #[],
        adj := #[#[1], #[0, 2], #[1]], auts := #[#[0, 1, 2], #[2, 1, 0]] }
    ]
  | 4 => #[
      { d := 4, bVec := #[1, 2, 2, 1], jVec := #[0, 0, 0, 0], ddd := #[],
        adj := #[#[1], #[0, 2], #[1, 3], #[2]], auts := #[#[0, 1, 2, 3], #[3, 2, 1, 0]] },
      { d := 4, bVec := #[3, 1, 1, 1], jVec := #[0, 0, 0, 0], ddd := #[],
        adj := #[#[1, 2, 3], #[0], #[0], #[0]],
        auts := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[0, 2, 1, 3], #[0, 2, 3, 1], #[0, 3, 1, 2], #[0, 3, 2, 1]] },
      { d := 4, bVec := #[2, 1, 1, 1], jVec := #[1, 1, 1, 0], ddd := #[(0, 1, 2)],
        adj := #[#[1, 2, 3], #[0, 2], #[0, 1], #[0]],
        auts := #[#[0, 1, 2, 3], #[0, 2, 1, 3]] },
      { d := 4, bVec := #[1, 1, 1, 1], jVec := #[2, 1, 2, 1], ddd := #[(0, 1, 2), (0, 2, 3)],
        adj := #[#[1, 2, 3], #[0, 2], #[0, 1, 3], #[0, 2]],
        auts := #[#[0, 1, 2, 3], #[0, 3, 2, 1], #[2, 1, 0, 3], #[2, 3, 0, 1]] }
    ]
  | _ => #[]

def cmpNatArrAux (a b : Array Nat) (i : Nat) : Ordering :=
  if h1 : i < a.size then
    if h2 : i < b.size then
      cmpThen (cmpNat a[i] b[i]) (cmpNatArrAux a b (i + 1))
    else cmpNat a.size b.size
  else cmpNat a.size b.size
termination_by a.size - i

@[inline] def cmpNatArr (a b : Array Nat) : Ordering :=
  cmpNatArrAux a b 0

def canonAutVec (auts : Array (Array Nat)) (v : Array Nat) : Array Nat :=
  auts.foldl (init := v) fun best p =>
    let pv := Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0
    if cmpNatArr pv best == .lt then pv else best

def compositions : Nat → Nat → Array (Array Nat)
  | n, 0 => if n == 0 then #[#[]] else #[]
  | n, 1 => #[#[n]]
  | n, k' + 1 =>
    (List.range (n + 1)).foldl (init := #[]) fun acc x =>
      (compositions (n - x) k').foldl (init := acc) fun a s => a.push (#[x] ++ s)
termination_by _ k => k

structure ICRow where
  fv : Nat
  gIdx : Nat
  tVec : Array Nat
  bVec : Array Nat
  mVec : Array Nat
  taus : Array VKey
  dddFs : Array FKey
  deriving Inhabited

def enumerateIC (p : AutoParams) (fv kCore : Nat) : Array ICRow :=
  let cat := opCatalog p.d
  let exclKeys : Array (Array Nat) := p.exclCore
  let hasExcl (gk : Nat) (tv : Array Nat) : Bool :=
    exclKeys.any fun e => e.size == 1 + p.d && e.getD 0 999 == gk && e.extract 1 e.size == tv
  let init : Array ICRow := #[]
  (List.range cat.size).foldl (init := init) fun out gIdx =>
    let g := cat[gIdx]!
    if g.ddd.size != fv then out
    else
      let baseV := Array.ofFn fun i : Fin p.d => 2 * g.bVec.getD i.val 0 + g.jVec.getD i.val 0
      let minT := Array.ofFn fun i : Fin p.d => p.degDMin - baseV.getD i.val 0
      let badMax := p.degDMax > 0 && (List.range p.d).any fun i => baseV.getD i 0 > p.degDMax
      let minSum := minT.foldl (· + ·) 0
      if badMax || kCore < minSum then out
      else
        let rem := kCore - minSum
        let deltas := compositions rem p.d
        let (_, out') := deltas.foldl (init := (FastSet.empty (deltas.size + 4) (K := Array Nat), out)) fun (seen, acc) delta =>
          let tVec := Array.ofFn fun i : Fin p.d => minT.getD i.val 0 + delta.getD i.val 0
          let mRaw := Array.ofFn fun i : Fin p.d => tVec.getD i.val 0 + baseV.getD i.val 0
          let okMax := p.degDMax == 0 || mRaw.all (· ≤ p.degDMax)
          let d4Cnt := mRaw.foldl (fun c m => if m == 4 then c + 1 else c) 0
          let okD4 := p.maxD4 < 0 || Int.ofNat d4Cnt ≤ p.maxD4
          let okAdj :=
            p.twoD4AdjGe8 == 0 || d4Cnt < 2 ||
            allIdx p.d fun i =>
              if mRaw.getD i 0 ≥ 8 then (g.adj.getD i #[]).any fun j => mRaw.getD j 0 == 4
              else true
          if !(okMax && okD4 && okAdj) then (seen, acc)
          else
            let canon := canonAutVec g.auts tVec
            if seen.map.contains canon then (seen, acc)
            else
              let seen' := seen.add canon
              if hasExcl gIdx canon then (seen', acc)
              else
                let mVec := Array.ofFn fun i : Fin p.d => canon.getD i.val 0 + baseV.getD i.val 0
                let taus := mVec.map fun mv => mkV1 tD (min mv p.degCap)
                let dddFs := g.ddd.map fun (u, v, w) =>
                  canonFKey tDDD ⟨taus.getD u default, none, 0⟩ ⟨taus.getD v default, none, 0⟩ ⟨taus.getD w default, none, 0⟩
                (seen', acc.push ⟨fv, gIdx, canon, g.bVec, mVec, taus, dddFs⟩)
        out'

def legalTbrTuples (d K degCap fHi : Nat) : Array (VKey × Nat × Nat × Nat) :=
  let out0 : Array (VKey × Nat × Nat × Nat) :=
    if fHi ≥ 4 then
      let hi := min d (fHi + 1)
      (List.range (if 4 < hi then hi - 4 else 0)).foldl (init := #[]) fun acc dr =>
        let r := 4 + dr
        acc.push (mkV1 tDi r, 0, 0, r)
    else #[]
  (List.range (if 1 < d then d - 1 else 0)).foldl (init := out0) fun acc1 db =>
    let b := 1 + db
    let rHi := min (d - b) (fHi + 1)
    (List.range rHi).foldl (init := acc1) fun acc2 r =>
      (List.range (K + 1)).foldl (init := acc2) fun acc3 t =>
        let deg := t + 2 * b + r
        if deg < 4 then acc3
        else acc3.push (mkV1 tD (min deg degCap), t, b, r)

/-! #### 6. Shared Fan & Arc Builders -/

@[inline] def capTau (degCap : Nat) (t : VKey) : VKey :=
  if t.tag == tDi && t.a0 > degCap then mkV1 tDi degCap else t

def buildTauBnd (p : AutoParams) : Array VKey :=
  let lo := if p.a == 1 then (if p.d == 1 then min p.degDMin p.degCap else p.degDMin) else 4
  if p.degCap < lo then #[]
  else (List.range (p.degCap - lo + 1)).toArray.map fun di => mkV1 tD (lo + di)

def buildTauInt (p : AutoParams) : Array VKey :=
  if p.fHi < 4 then #[]
  else
    let hi := min p.d (p.fHi + 1)
    if hi ≤ 4 then #[]
    else
      let raw := (List.range (hi - 4)).toArray.map fun dr => mkV1 tDi (4 + dr)
      let cap := p.a == 1 || p.e1 > 0 || p.e2 > 0 || p.degDMin > 4 || raw.any (fun t => t.a0 > p.degCap)
      if !cap then raw
      else
        let s := raw.foldl (init := FastSet.empty raw.size) fun st t => st.add (capTau p.degCap t)
        s.toSorted cmpVKey

def buildSigmas (p : AutoParams) : Array DPState :=
  let xbs : Array Nat := if p.a == 1 && p.d == 2 then #[0, 1] else #[0, 1, 2]
  let n0 := xbs.foldl (init := #[]) fun acc1 xb =>
    (List.range (p.gMax + 1)).foldl (init := acc1) fun acc2 g =>
      acc2.push ⟨false, xb, g, 0, 0⟩
  if p.a == 0 then n0
  else
    xbs.foldl (init := n0) fun acc1 xb =>
      (List.range (p.gLpMax + 1)).foldl (init := acc1) fun acc2 gL =>
        (List.range (p.gLpMax + 1 - gL)).foldl (init := acc2) fun acc3 gR =>
          acc3.push ⟨true, xb, 0, gL, gR⟩

def buildGbs (p : AutoParams) : Array Nat :=
  if p.a == 1 then #[0, 1, 3] else #[0, 1, 2]

def sooFanStd (sv : VKey) (sig : DPState) (gbP gbN : Nat) (ekL ekR : EKey)
    (inFn : VKey → EKey) : Array FKey × Array BBase :=
  let g := sig.g
  if g == 0 then (#[], #[])
  else
    let oL := oSharedStd gbP (min g 2)
    let oR := oSharedStd (min g 2) gbN
    let oSeq := (#[oL] ++ (List.range (g - 1)).toArray.map (o3Std g)).push oR
    let fs := Array.ofFn fun i : Fin g =>
      let oa := oSeq[i.val]!
      let ob := oSeq[i.val + 1]!
      let eka := if i.val == 0 then ekL else inFn oa
      let ekb := if i.val + 1 == g then ekR else inFn ob
      canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
    let bs := Array.ofFn fun i : Fin g =>
      let oa := oSeq[i.val]!
      let ob := oSeq[i.val + 1]!
      ⟨oa, ob, mkOO oa ob, false, 0⟩
    (fs, bs)

def sooFanLp (sig : DPState) (gbP gbN : Nat) : Array FKey × Array BBase × Option BBase × Array BBase :=
  let sv := sig.sv
  if !sig.isLp then
    let g := sig.g
    if g == 0 then (#[], #[], none, #[])
    else
      let gbi := 1
      let oL := oSharedLp gbP gbi
      let oR := oSharedLp gbi gbN
      let oSeq := (#[oL] ++ Array.replicate (g - 1) (mkV0 tO3)).push oR
      let fs := Array.ofFn fun i : Fin g =>
        let oa := oSeq[i.val]!
        let ob := oSeq[i.val + 1]!
        let eka := mkE1 (if i.val == 0 then tSO_L else tSO_in) (.vtx oa)
        let ekb := mkE1 (if i.val + 1 == g then tSO_R else tSO_in) (.vtx ob)
        canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
      let bs := Array.ofFn fun i : Fin g =>
        let oa := oSeq[i.val]!
        let ob := oSeq[i.val + 1]!
        ⟨oa, ob, mkOO oa ob, true, 0⟩
      (fs, bs, none, #[])
  else
    let gL := sig.gL
    let gR := sig.gR
    let oA := if gL == 0 then oSharedLp gbP 3 else mkV0 tO_LA
    let oD := if gR == 0 then oSharedLp 3 gbN else mkV0 tO_LD
    let ekPA := mkE1 tSO_LP_A (.vtx oA)
    let ekPD := mkE1 tSO_LP_D (.vtx oD)
    let ekAD := mkOOLad oA oD
    let fPad : FKey := ⟨tPAD, ⟨sv, some ekAD, 1⟩, ⟨oA, some ekPD, -1⟩, ⟨oD, some ekPA, 1⟩⟩
    let bPad : BBase := ⟨oA, oD, ekAD, true, 1⟩
    let (fsL, bsL) :=
      if gL == 0 then (#[], #[])
      else
        let oSeqL := (#[oSharedLp gbP 1] ++ Array.replicate (gL - 1) (mkV0 tO3)).push oA
        let f := Array.ofFn fun i : Fin gL =>
          let oa := oSeqL[i.val]!; let ob := oSeqL[i.val + 1]!
          let eka := mkE1 (if i.val == 0 then tSO_L else tSO_in) (.vtx oa)
          let ekb := if i.val + 1 == gL then ekPA else mkE1 tSO_in (.vtx ob)
          canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
        let b := Array.ofFn fun i : Fin gL =>
          let oa := oSeqL[i.val]!; let ob := oSeqL[i.val + 1]!
          ⟨oa, ob, mkOO oa ob, true, 0⟩
        (f, b)
    let (fsR, bsR) :=
      if gR == 0 then (#[], #[])
      else
        let oSeqR := (#[oD] ++ Array.replicate (gR - 1) (mkV0 tO3)).push (oSharedLp 1 gbN)
        let f := Array.ofFn fun i : Fin gR =>
          let oa := oSeqR[i.val]!; let ob := oSeqR[i.val + 1]!
          let eka := if i.val == 0 then ekPD else mkE1 tSO_in (.vtx oa)
          let ekb := mkE1 (if i.val + 1 == gR then tSO_R else tSO_in) (.vtx ob)
          canonFKey tSOO ⟨sv, some (mkOO oa ob), 1⟩ ⟨oa, some ekb, -1⟩ ⟨ob, some eka, 1⟩
        let b := Array.ofFn fun i : Fin gR =>
          let oa := oSeqR[i.val]!; let ob := oSeqR[i.val + 1]!
          ⟨oa, ob, mkOO oa ob, true, 0⟩
        (f, b)
    ((fsL.push fPad) ++ fsR, bsL, some bPad, bsR)

@[inline] def mkSDDFace (p : AutoParams) (sig : DPState) (tL tR : VKey) (tagL tagR : Nat) : FKey :=
  if p.a == 1 then
    let ekDD := mkE2 tDD (.vtx (if cmpVKey tL tR == .gt then tR else tL)) (.vtx (if cmpVKey tL tR == .gt then tL else tR))
    let sgnDD : Int := if tL == tR then 0 else if cmpVKey tL tR == .lt then 1 else -1
    canonFKey tSDD ⟨sig.sv, some ekDD, sgnDD⟩ ⟨tL, some (sdKeyLp sig tR), 1⟩ ⟨tR, some (sdKeyLp sig tL), -1⟩
  else
    canonFKey tSDD ⟨sig.svStd, none, 0⟩ ⟨tR, some (sdKeyStd tagL tL), -1⟩ ⟨tL, some (sdKeyStd tagR tR), 1⟩

@[inline] def mkSSOFace (p : AutoParams) (s1 s2 : DPState) (gb1R gb2L : Nat) : FKey :=
  if p.a == 1 then
    let oM := oSharedLp gb1R gb2L
    let ekSS := ssKeyLp s1 s2
    canonFKey tSSO ⟨s1.sv, some (soKeyLp s2 false oM), -1⟩ ⟨oM, some ekSS, -1⟩ ⟨s2.sv, some (soKeyLp s1 true oM), 1⟩
  else
    let oR := oSharedStd gb1R gb2L
    let ekSS := ssKeyStd s1 s2
    let e1 := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g oR
    let e2 := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g oR
    canonFKey tSSO ⟨s1.svStd, some e2, -1⟩ ⟨oR, some ekSS, -1⟩ ⟨s2.svStd, some e1, 1⟩

@[inline] def mkDSSFace (p : AutoParams) (s1 s2 : DPState) (tau : VKey) (ekSS : EKey) : FKey :=
  if p.a == 1 then
    canonFKey tDSS ⟨s1.sv, some (sdKeyLp s2 tau), 1⟩ ⟨s2.sv, some (sdKeyLp s1 tau), -1⟩ ⟨tau, some ekSS, 1⟩
  else
    let e1 := sdKeyStd (if s1.xb == 0 then tSD_0 else tSD_R) tau
    let e2 := sdKeyStd (if s2.xb == 0 then tSD_0 else tSD_L) tau
    canonFKey tDSS ⟨s1.svStd, some e2, 1⟩ ⟨s2.svStd, some e1, -1⟩ ⟨tau, some ekSS, 1⟩

structure Ear2Shape where
  svT : VKey
  svM : VKey
  fsBase : Array FKey
  bsBase : Array BBase
  ga1 : Nat
  gb2 : Nat
  ekRoot : EKey
  deriving Inhabited

def buildEar2Shape (p : AutoParams) (s1 s2 : DPState) (kindTag gT gM : Nat) : Ear2Shape :=
  let sv1 := s1.svStd; let gb1 := s1.gbStd; let xb1b := min s1.xb 1
  let sv2 := s2.svStd; let gb2 := s2.gbStd; let xb2b := min s2.xb 1
  let sT : DPState := ⟨false, 0, gT, 0, 0⟩
  let sM : DPState := ⟨false, 0, gM, 0, 0⟩
  let svT := if p.e2tp == 1 then mkV1 tS_EAR2_T gT else sT.svStd
  let svM := if p.e2tp == 1 then mkV1 tS_EAR2_M gM else sM.svStd
  let gbT := min gT 2; let gbM := min gM 2
  let ekRootShared := ssKeyStd s1 s2
  let ekRoot :=
    if p.e2es == 0 then ekRootShared
    else if p.e2es == 1 then mkE0 tSS_EAR2_ROOT
    else mkE5 tSS_EAR2_ROOT (.int gT) (.int gM) (.tag kindTag) (.int xb1b) (.int xb2b)
  let ekMid :=
    if p.e2es == 0 then mkE1 tSS_p2 (.tag kindTag)
    else if p.e2es == 1 then mkE0 tSS_EAR2_MID
    else mkE3 tSS_EAR2_MID (.int gT) (.int gM) (.tag kindTag)
  if kindTag == t2L then
    let o1 := oSharedStd gb1 gbT; let o2 := oSharedStd gbT gbM; let o3 := oSharedStd gbM gb2
    let ek1T :=
      if p.e2es == 0 then ssKeyStd s1 sT
      else if p.e2es == 1 then mkE1 tSS_EAR2_TW (.int xb1b)
      else mkE4 tSS_EAR2_1T (.int gT) (.int gM) (.tag kindTag) (.int xb1b)
    let ekTM :=
      if p.e2es == 0 then ssKeyStd sT sM
      else if p.e2es == 1 then mkE0 tSS_EAR2_TM
      else mkE3 tSS_EAR2_TM (.int gT) (.int gM) (.tag kindTag)
    let ekM2 :=
      if p.e2es == 0 then ssKeyStd sM s2
      else if p.e2es == 1 then mkE1 tSS_EAR2_MW (.int xb2b)
      else mkE4 tSS_EAR2_M2 (.int gT) (.int gM) (.tag kindTag) (.int xb2b)
    let eTL :=
      if p.e2es == 0 then soKeyStd tSO_L gT o1
      else if p.e2es == 1 then mkE1 tSO_EAR2_TL (.vtx o1)
      else mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx o1)
    let eTR :=
      if p.e2es == 0 then soKeyStd tSO_R gT o2
      else if p.e2es == 1 then mkE1 tSO_EAR2_TR (.vtx o2)
      else mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eML :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o2
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o2)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eMR :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o3
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o3)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx o3)
    let inT := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gT ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_TIN (.vtx ol)
      else mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let inM := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gM ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_MIN (.vtx ol)
      else mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let e1R := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g o1
    let e2L := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g o3
    let f1 := canonFKey tSSS ⟨sv1, some ekM2, 1⟩ ⟨sv2, some ekMid, 1⟩ ⟨svM, some ekRoot, -1⟩
    let f2 := canonFKey tSSS ⟨sv1, some ekTM, 1⟩ ⟨svM, some ek1T, 1⟩ ⟨svT, some ekMid, -1⟩
    let sso1 := canonFKey tSSO ⟨sv1, some eTL, -1⟩ ⟨o1, some ek1T, -1⟩ ⟨svT, some e1R, 1⟩
    let sso2 := canonFKey tSSO ⟨svT, some eML, -1⟩ ⟨o2, some ekTM, -1⟩ ⟨svM, some eTR, 1⟩
    let sso3 := canonFKey tSSO ⟨svM, some e2L, -1⟩ ⟨o3, some ekM2, -1⟩ ⟨sv2, some eMR, 1⟩
    let (fT, bT) := sooFanStd svT sT gb1 gbM eTL eTR inT
    let (fM, bM) := sooFanStd svM sM gbT gb2 eML eMR inM
    ⟨svT, svM, (#[f1, f2, sso1, sso2, sso3] ++ fT) ++ fM, bT ++ bM, gbT, gbM, ekRoot⟩
  else
    let o1 := oSharedStd gb1 gbM; let o2 := oSharedStd gbM gbT; let o3 := oSharedStd gbT gb2
    let ek1M :=
      if p.e2es == 0 then ssKeyStd s1 sM
      else if p.e2es == 1 then mkE1 tSS_EAR2_MW (.int xb1b)
      else mkE4 tSS_EAR2_1M (.int gT) (.int gM) (.tag kindTag) (.int xb1b)
    let ekMT :=
      if p.e2es == 0 then ssKeyStd sM sT
      else if p.e2es == 1 then mkE0 tSS_EAR2_TM
      else mkE3 tSS_EAR2_MT (.int gT) (.int gM) (.tag kindTag)
    let ekT2 :=
      if p.e2es == 0 then ssKeyStd sT s2
      else if p.e2es == 1 then mkE1 tSS_EAR2_TW (.int xb2b)
      else mkE4 tSS_EAR2_T2 (.int gT) (.int gM) (.tag kindTag) (.int xb2b)
    let eML :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_L) gM o1
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.vtx o1)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_ML) (.int gT) (.int gM) (.tag kindTag) (.vtx o1)
    let eMR :=
      if p.e2es == 0 then soKeyStd (if gM == 0 then tSO_ss else tSO_R) gM o2
      else if p.e2es == 1 then mkE1 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.vtx o2)
      else mkE4 (if gM == 0 then tSO_EAR2_M0 else tSO_EAR2_MR) (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eTL :=
      if p.e2es == 0 then soKeyStd tSO_L gT o2
      else if p.e2es == 1 then mkE1 tSO_EAR2_TL (.vtx o2)
      else mkE4 tSO_EAR2_TL (.int gT) (.int gM) (.tag kindTag) (.vtx o2)
    let eTR :=
      if p.e2es == 0 then soKeyStd tSO_R gT o3
      else if p.e2es == 1 then mkE1 tSO_EAR2_TR (.vtx o3)
      else mkE4 tSO_EAR2_TR (.int gT) (.int gM) (.tag kindTag) (.vtx o3)
    let inT := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gT ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_TIN (.vtx ol)
      else mkE4 tSO_EAR2_TIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let inM := fun ol =>
      if p.e2es == 0 then soKeyStd tSO_in gM ol
      else if p.e2es == 1 then mkE1 tSO_EAR2_MIN (.vtx ol)
      else mkE4 tSO_EAR2_MIN (.int gT) (.int gM) (.tag kindTag) (.vtx ol)
    let e1R := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g o1
    let e2L := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g o3
    let f1 := canonFKey tSSS ⟨sv1, some ekMid, 1⟩ ⟨sv2, some ek1M, 1⟩ ⟨svM, some ekRoot, -1⟩
    let f2 := canonFKey tSSS ⟨svM, some ekT2, 1⟩ ⟨sv2, some ekMT, 1⟩ ⟨svT, some ekMid, -1⟩
    let sso1 := canonFKey tSSO ⟨sv1, some eML, -1⟩ ⟨o1, some ek1M, -1⟩ ⟨svM, some e1R, 1⟩
    let sso2 := canonFKey tSSO ⟨svM, some eTL, -1⟩ ⟨o2, some ekMT, -1⟩ ⟨svT, some eMR, 1⟩
    let sso3 := canonFKey tSSO ⟨svT, some e2L, -1⟩ ⟨o3, some ekT2, -1⟩ ⟨sv2, some eTR, 1⟩
    let (fM, bM) := sooFanStd svM sM gb1 gbT eML eMR inM
    let (fT, bT) := sooFanStd svT sT gbM gb2 eTL eTR inT
    ⟨svT, svM, (#[f1, f2, sso1, sso2, sso3] ++ fM) ++ fT, bM ++ bT, gbM, gbT, ekRoot⟩

structure Ear1Shape where
  svT : VKey
  fsBase : Array FKey
  bsBase : Array BBase
  gbT : Nat
  ekSS : EKey
  deriving Inhabited

def buildEar1StdShape (p : AutoParams) (s1 s2 : DPState) (gT : Nat) : Ear1Shape :=
  let sv1 := s1.svStd; let gb1 := s1.gbStd
  let sv2 := s2.svStd; let gb2 := s2.gbStd
  let sT : DPState := ⟨false, 0, gT, 0, 0⟩
  let svT := if p.etp == 1 then mkV1 tS_EAR gT else sT.svStd
  let gbT := min gT 2
  let oL := oSharedStd gb1 gbT; let oR := oSharedStd gbT gb2
  let ekSS :=
    if p.ees == 1 then mkE3 tSS_EAR_ROOT (.int gT) (.int (min s1.xb 1)) (.int (min s2.xb 1))
    else ssKeyStd s1 s2
  let ekL := if p.ees == 1 then mkE2 tSS_EAR_L (.int gT) (.int (min s1.xb 1)) else ssKeyStd s1 sT
  let ekR := if p.ees == 1 then mkE2 tSS_EAR_R (.int gT) (.int (min s2.xb 1)) else ssKeyStd sT s2
  let eTL :=
    if p.ees == 1 then mkE2 tSO_EAR_TL (.int gT) (.vtx oL)
    else soKeyStd (if gT == 0 then tSO_ss else tSO_L) gT oL
  let eTR :=
    if p.ees == 1 then mkE2 (if gT == 0 then tSO_EAR_TL else tSO_EAR_TR) (.int gT) (.vtx oR)
    else soKeyStd (if gT == 0 then tSO_ss else tSO_R) gT oR
  let inFn := fun ol =>
    if p.ees == 1 then mkE2 tSO_EAR_IN (.int gT) (.vtx ol)
    else soKeyStd tSO_in gT ol
  let e1R := soKeyStd (if s1.g == 0 then tSO_ss else tSO_R) s1.g oL
  let e2L := soKeyStd (if s2.g == 0 then tSO_ss else tSO_L) s2.g oR
  let fSSS := canonFKey tSSS ⟨sv1, some ekR, 1⟩ ⟨svT, some ekSS, -1⟩ ⟨sv2, some ekL, 1⟩
  let fSSOL := canonFKey tSSO ⟨sv1, some eTL, -1⟩ ⟨oL, some ekL, -1⟩ ⟨svT, some e1R, 1⟩
  let fSSOR := canonFKey tSSO ⟨svT, some e2L, -1⟩ ⟨oR, some ekR, -1⟩ ⟨sv2, some eTR, 1⟩
  let (fFan, bFan) := sooFanStd svT sT gb1 gb2 eTL eTR inFn
  ⟨svT, #[fSSS, fSSOL, fSSOR] ++ fFan, bFan, gbT, ekSS⟩

/-! #### 7. Donor Price-Table Map Builder (`v_all, e_all, o_verts` canonical order) -/

structure DonorMaps where
  L : Int
  cp : Int
  ptMode : Nat
  pMap : FastMap VKey
  lxMap : FastMap EKey
  leMap : FastMap EKey
  p1Map : FastMap VKey
  p2Map : FastMap VKey

def touchFaceSets (fs : FKey) (vSet : FastSet VKey) (eSet : FastSet EKey) (oSet : FastSet VKey)
    (updO : Bool) : FastSet VKey × FastSet EKey × FastSet VKey :=
  let step (st : FastSet VKey × FastSet EKey × FastSet VKey) (c : FCorner) :=
    let (vs, es, os) := st
    let vs1 := vs.add c.v
    let os1 := if updO && isOVertTag c.v.tag then os.add c.v else os
    let es1 :=
      match c.e with
      | some ek => if c.sgn != 0 then es.add ek else es
      | none => es
    (vs1, es1, os1)
  step (step (step (vSet, eSet, oSet) fs.c0) fs.c1) fs.c2

def touchFaceArr (fsArr : Array FKey) (vSet : FastSet VKey) (eSet : FastSet EKey) (oSet : FastSet VKey)
    (updO : Bool) : FastSet VKey × FastSet EKey × FastSet VKey :=
  fsArr.foldl (init := (vSet, eSet, oSet)) fun (vs, es, os) f => touchFaceSets f vs es os updO

def touchBBase (b : BBase) (vSet : FastSet VKey) (eSet : FastSet EKey) (oSet : FastSet VKey)
    (updO : Bool) : FastSet VKey × FastSet EKey × FastSet VKey :=
  let vs := (vSet.add b.ou).add b.ov
  let os := if updO then (oSet.add b.ou).add b.ov else oSet
  (vs, eSet.add b.ek, os)

def buildVEOSets (p : AutoParams) : FastSet VKey × FastSet EKey × FastSet VKey :=
  let tauBnd := buildTauBnd p
  let tauInt := buildTauInt p
  let tauAll := tauBnd ++ tauInt
  let sigs := buildSigmas p
  let gbs := buildGbs p
  let isD1Prune := p.d == 1 && p.pruneD1
  let loK := p.degDMin
  let hiK := if p.degDMax > 0 then p.degDMax else min p.K p.degCap
  let activeTaus : Array VKey :=
    if !isD1Prune then tauBnd
    else
      let s := (List.range (hiK - loK + 1)).foldl (init := FastSet.empty 16) fun acc dt =>
        acc.add (mkV1 tD (min (loK + dt) p.degCap))
      s.toSorted cmpVKey
  let activeTau (t : VKey) : Bool :=
    if !isD1Prune then true else activeTaus.any (· == t)
  let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
  -- Base vSet / oSet / eSet
  let v0 : FastSet VKey := tauAll.foldl (init := FastSet.empty 128) (·.add ·)
  let o0 : FastSet VKey :=
    if p.a == 1 then
      #[mkV0 tO_LA, mkV0 tO_LD, mkV0 tO5, mkV0 tO4, mkV0 tO3].foldl (init := FastSet.empty 16) (·.add ·)
    else
      let base := #[mkV0 tO5, mkV2 tO4 0 0, mkV2 tO4 0 1, mkV2 tO4 1 0, mkV2 tO4 1 1].foldl
        (init := FastSet.empty 32) (·.add ·)
      (List.range (if 2 ≤ p.gMax then p.gMax - 1 else 0)).foldl (init := base) fun st dg =>
        let g := 2 + dg
        (List.range (g - 1)).foldl (init := st) fun st2 pos => st2.add (o3Std g pos)
  let v0 := o0.items.foldl (init := v0) (·.add ·)
  let v0 := sigs.foldl (init := v0) fun st s => st.add (if p.a == 1 then s.sv else s.svStd)
  let e0 : FastSet EKey := FastSet.empty 256
  let o0 := if isD1Prune then FastSet.empty 16 else o0
  let v0 := if isD1Prune then
      tauAll.filter activeTau |>.foldl (init := FastSet.empty 64) (·.add ·)
    else if p.ooCutSep > 0 then
      o0.items.foldl (init := tauAll.foldl (init := FastSet.empty 64) (·.add ·)) (·.add ·)
    else v0
  let updO := isD1Prune
  let ooMode := p.ooCutSep
  let touchSpecOO (spBs : BBase) (ck : Nat) (ci cj : Int) (st : FastSet VKey × FastSet EKey × FastSet VKey) :=
    let ek := newOOEk spBs.ek ck ooMode ci cj
    touchBBase { spBs with ek } st.1 st.2.1 st.2.2 updO
  let touchFan (fs : Array FKey) (bs : Array BBase) (isEar1 : Bool) (st : FastSet VKey × FastSet EKey × FastSet VKey) :=
    if ooMode == 0 && !(isD1Prune) then
      let st1 := touchFaceArr fs st.1 st.2.1 st.2.2 updO
      bs.foldl (init := st1) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
    else
      let pats := expandNormPats bs.size p.e1 p.e2 p.a
      let off := if isEar1 then 4 else 0
      pats.foldl (init := st) fun a pat =>
        let (a', fsMut) := (List.range bs.size).foldl (init := (a, fs)) fun (aa, ff) idx =>
          let (ck, ci, cj) := pat.specs[idx]!
          let oldB := bs[idx]!
          let nek := newOOEk oldB.ek ck ooMode ci cj
          let ff' := if nek != oldB.ek then ff.set! (off + idx) (renameOOInSOO ff[off + idx]! oldB.ek nek) else ff
          (touchSpecOO oldB ck ci cj aa, ff')
        touchFaceArr fsMut a'.1 a'.2.1 a'.2.2 updO
  -- A1
  let st := sigs.foldl (init := (v0, e0, o0)) fun st1 s =>
    if isD1Prune && s.xb != 0 then st1
    else if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then st1
    else
      gbs.foldl (init := st1) fun st2 gbP =>
        if p.a == 1 && s.isLp && gbP == 3 then st2
        else gbs.foldl (init := st2) fun st3 gbN =>
          if p.a == 1 && s.isLp && gbN == 3 then st3
          else
            if p.a == 1 then
              let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
              let st4 := touchFaceArr fs st3.1 st3.2.1 st3.2.2 updO
              let st5 := bsL.foldl (init := st4) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
              let st6 := match padOpt with | some bp => touchBBase bp st5.1 st5.2.1 st5.2.2 updO | none => st5
              let st7 := bsR.foldl (init := st6) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
              (st7.1.add s.sv, st7.2.1, st7.2.2)
            else
              let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
              let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
              let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
              let st4 := touchFan fs bs false st3
              (st4.1.add s.svStd, st4.2.1, st4.2.2)
  -- A2 (xb == 1) and A2_psi (xb == 2)
  let st := if isD1Prune then st else
    sigs.foldl (init := st) fun st1 s =>
      if s.xb == 0 then st1
      else
        tauBnd.foldl (init := st1) fun st2 tL =>
          tauBnd.foldl (init := st2) fun st3 tR =>
            if s.xb == 1 then
              let f := mkSDDFace p s tL tR tSD_L tSD_R
              let st4 := touchFaceSets f st3.1 st3.2.1 st3.2.2 updO
              st4
            else
              let f1 := mkSDDFace p s tL tR tSD_L tSD_M
              let f2 := mkSDDFace p s tL tR tSD_M tSD_M
              let f3 := mkSDDFace p s tL tR tSD_M tSD_R
              let st4 := touchFaceSets f1 st3.1 st3.2.1 st3.2.2 updO
              let st5 := touchFaceSets f2 st4.1 st4.2.1 st4.2.2 updO
              touchFaceSets f3 st5.1 st5.2.1 st5.2.2 updO
  -- A3
  let st := sigs.foldl (init := st) fun st1 s1 =>
    if isD1Prune && s1.xb != 0 then st1
    else sigs.foldl (init := st1) fun st2 s2 =>
      if isD1Prune && s2.xb != 0 then st2
      else if p.a == 1 && s1.isLp && s2.isLp then st2
      else
        let ekSS := if p.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
        let fSSO := mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)
        let hasTau := tauBnd.any activeTau
        let st3 := if hasTau then touchFaceSets fSSO st2.1 st2.2.1 st2.2.2 updO else st2
        tauBnd.foldl (init := st3) fun st4 tau =>
          if !activeTau tau then st4
          else if p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then st4
          else
            let fDSS := mkDSSFace p s1 s2 tau ekSS
            touchFaceSets fDSS st4.1 st4.2.1 st4.2.2 updO
  -- A3_ear
  let st := if p.allowS1 == 0 then st else
    sigs.foldl (init := st) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else if p.a == 1 && s1.isLp && s2.isLp then st2
        else if p.a == 1 then
          let ekSS := ssKeyLp s1 s2
          let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
            let sT : DPState := ⟨false, 0, gT, 0, 0⟩
            let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
            let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
            let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
            let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
            let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
            let (fFan, bFan, _, _) := sooFanLp sT s1.gbR s2.gbL
            let sb := touchFaceArr (#[fSSS, fL, fR] ++ fFan) sa.1 sa.2.1 sa.2.2 updO
            let sc := bFan.foldl (init := sb) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
            let sd := (sc.1.add sT.sv, sc.2.1, sc.2.2)
            tauBnd.foldl (init := sd) fun se tau =>
              if !activeTau tau then se
              else touchFaceSets (mkDSSFace p s1 s2 tau ekSS) se.1 se.2.1 se.2.2 updO
          if s1.isLp || s2.isLp then st3
          else
            (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
              (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
                if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
                else
                  let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                  let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
                  let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
                  let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                  let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
                  let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
                  let (fsLf, bsL, padOpt, bsR) := sooFanLp sT s1.gbR s2.gbL
                  let sc := touchFaceArr (#[fSSS, fL, fR] ++ fsLf) sb.1 sb.2.1 sb.2.2 updO
                  let sd := bsL.foldl (init := sc) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
                  let se := match padOpt with | some bp => touchBBase bp sd.1 sd.2.1 sd.2.2 updO | none => sd
                  let sf := bsR.foldl (init := se) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
                  let sg := (sf.1.add sT.sv, sf.2.1, sf.2.2)
                  tauBnd.foldl (init := sg) fun sh tau =>
                    if !activeTau tau then sh
                    else touchFaceSets (mkDSSFace p s1 s2 tau ekSS) sh.1 sh.2.1 sh.2.2 updO
        else
          (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
            if p.reg == 0 && gT < 1 then sa
            else
              let sh := buildEar1StdShape p s1 s2 gT
              let sa1 := (sa.1.add sh.svT, sa.2.1, sa.2.2)
              let hasTau := tauBnd.any activeTau
              if !hasTau then sa1
              else
                let dss0 := mkDSSFace p s1 s2 (tauBnd.find? activeTau |>.getD (mkV1 tD 4)) sh.ekSS
                let sa2 := touchFan (#[dss0] ++ sh.fsBase) sh.bsBase true sa1
                tauBnd.foldl (init := sa2) fun sb tau =>
                  if !activeTau tau then sb
                  else touchFaceSets (mkDSSFace p s1 s2 tau sh.ekSS) sb.1 sb.2.1 sb.2.2 updO
  -- A3_ear2
  let st := if p.maxC2 == 0 then st else
    sigs.foldl (init := st) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else #[t2L, t2R].foldl (init := st2) fun st3 kindTag =>
          (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
            let gT := 1 + dgT
            let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
            (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
              if !((gT ≤ effMp)) then st5
              else
                let sh := buildEar2Shape p s1 s2 kindTag gT gM
                let sa1 := ((st5.1.add sh.svT).add sh.svM, st5.2.1, st5.2.2)
                let sa2 := touchFaceArr sh.fsBase sa1.1 sa1.2.1 sa1.2.2 updO
                let sa3 :=
                  if ooMode == 0 then
                    sh.bsBase.foldl (init := sa2) fun a b => touchBBase b a.1 a.2.1 a.2.2 updO
                  else
                    let pats := expandNormPats sh.bsBase.size p.e1 p.e2 0
                    pats.foldl (init := sa2) fun a pat =>
                      (List.range sh.bsBase.size).foldl (init := a) fun aa idx =>
                        let (ck, ci, cj) := pat.specs[idx]!
                        touchSpecOO sh.bsBase[idx]! ck ci cj aa
                tauBnd.foldl (init := sa3) fun sb tau =>
                  if !activeTau tau then sb
                  else touchFaceSets (mkDSSFace p s1 s2 tau sh.ekRoot) sb.1 sb.2.1 sb.2.2 updO
  -- cond_B
  let st := if p.fHi < 1 || isD1Prune then st else
    (List.range tauAll.size).foldl (init := st) fun st1 i0 =>
      (List.range (tauAll.size - i0)).foldl (init := st1) fun st2 di1 =>
        let i1 := i0 + di1
        (List.range (tauAll.size - i1)).foldl (init := st2) fun st3 di2 =>
          let i2 := i1 + di2
          let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
          let f :=
            if p.a == 1 then
              let mkDD (a b : VKey) : Option EKey × Int :=
                let lo := if cmpVKey a b == .gt then b else a
                let hi := if cmpVKey a b == .gt then a else b
                (some (mkE2 tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if cmpVKey a b == .lt then 1 else -1)
              let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
              canonFKey tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
            else
              canonFKey tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
          touchFaceSets f st3.1 st3.2.1 st3.2.2 updO
  -- Keep exact non-ooCutSep donor vSet/eSet for dead-face parity when needed (unused dead entries only in donor!)
  let st :=
    if !isD1Prune && ooMode == 0 && p.a == 0 && (p.reg == 0 || p.allowS1 == 0) then
      -- RB_EAR / CCZ registered all reg=1, allowS1=1 A1 and A3_ear labels before filtering
      let st1 := sigs.foldl (init := st) fun sA s =>
        gbs.foldl (init := sA) fun sB gbP =>
          gbs.foldl (init := sB) fun sC gbN =>
            let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
            let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
            let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
            let sD := touchFaceArr fs sC.1 sC.2.1 sC.2.2 false
            bs.foldl (init := sD) fun a b => touchBBase b a.1 a.2.1 a.2.2 false
      if p.allowS1 == 0 && p.e1 == 0 && p.e2 == 0 then
        sigs.foldl (init := st1) fun sA s1 =>
          sigs.foldl (init := sA) fun sB s2 =>
            (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
              let sh := buildEar1StdShape { p with etp := 0, ees := 0 } s1 s2 gT
              let sD := touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
              let sE := sh.bsBase.foldl (init := sD) fun a b => touchBBase b a.1 a.2.1 a.2.2 false
              tauBnd.foldl (init := sE) fun sF tau =>
                touchFaceSets (mkDSSFace p s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false
      else if p.allowS1 == 0 && p.e2 == 0 then
        sigs.foldl (init := st1) fun sA s1 =>
          sigs.foldl (init := sA) fun sB s2 =>
            (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
              let sh := buildEar1StdShape { p with etp := 0, ees := 0 } s1 s2 gT
              let sD := touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
              let sE := sh.bsBase.foldl (init := sD) fun a b => touchBBase b a.1 a.2.1 a.2.2 false
              tauBnd.foldl (init := sE) fun sF tau =>
                touchFaceSets (mkDSSFace p s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false
      else if p.allowS1 == 1 && p.e1 == 0 && p.e2 == 0 && p.s1gMax < p.gMax then
        sigs.foldl (init := st1) fun sA s1 =>
          sigs.foldl (init := sA) fun sB s2 =>
            (List.range (p.gMax + 1)).foldl (init := sB) fun sC gT =>
              let sh := buildEar1StdShape { p with etp := 0, ees := 0 } s1 s2 gT
              let sD := touchFaceArr sh.fsBase (sC.1.add sh.svT) sC.2.1 sC.2.2 false
              let sE := sh.bsBase.foldl (init := sD) fun a b => touchBBase b a.1 a.2.1 a.2.2 false
              tauBnd.foldl (init := sE) fun sF tau =>
                touchFaceSets (mkDSSFace p s1 s2 tau sh.ekSS) sF.1 sF.2.1 sF.2.2 false
      else st1
    else st
  -- Also note: when maxC2=1 and factoredC6=1, the factored-C6 builder runs the base maxC2=0 pass first,
  -- and e1=0, e2=0 with degDMin>4 keeps RB_EAR's tau_bnd = 4..degCap. Already handled in buildTauBnd.
  st

def buildDonorMapsDiag (ds : K4DonorSpec) : Except String DonorMaps := do
  let p : AutoParams := {
    B := ds.B, K := ds.K, d := ds.d, e1 := ds.e1, a := ds.a, e2 := ds.e2,
    gMax := ds.gMax, gLpMax := ds.gLpMax, s1gMax := ds.s1gMax, degCap := ds.degCap,
    reg := 1, allowS1 := ds.allowS1, fLo := 0, fHi := ds.fHi,
    degDMin := ds.degDMin, degDMax := ds.degDMax, maxD4 := ds.maxD4,
    twoD4AdjGe8 := ds.twoD4AdjGe8, maxC2 := ds.maxC2, maxMp := ds.maxMp,
    etp := ds.etp, ees := ds.ees, e2tp := ds.e2tp, e2es := ds.e2es,
    useIc := ds.useIc, kOff := ds.kOff, icLe := ds.icLe,
    ooCutSep := ds.ooCutSep, no00 := ds.no00, mTauMode := ds.mTauMode,
    gThrPrice := ds.gThrPrice, factoredC6 := ds.factoredC6, exclCore := #[],
    pruneD1 := (ds.ptMode != 4)
  }
  let (vSet, eSet, oSet) := buildVEOSets p
  let vS := vSet.toSorted cmpVKey
  let eS := eSet.toSorted cmpEKey
  let oS := oSet.toSorted cmpVKey
  let some pMap := buildSortedMap vS ds.pArr | throw s!"donor_v:{vS.size}!={ds.pArr.size}(d={ds.d},e1={ds.e1},a={ds.a},e2={ds.e2},mc2={ds.maxC2},fc6={ds.factoredC6},ocs={ds.ooCutSep},as1={ds.allowS1},s1g={ds.s1gMax},gm={ds.gMax},ddm={ds.degDMin})"
  let some lxMap := buildSortedMap eS ds.lxArr | throw s!"donor_e:{eS.size}!={ds.lxArr.size}(d={ds.d},e1={ds.e1},a={ds.a},e2={ds.e2},mc2={ds.maxC2},fc6={ds.factoredC6},ocs={ds.ooCutSep},as1={ds.allowS1},s1g={ds.s1gMax},gm={ds.gMax},ddm={ds.degDMin})"
  let some leMap := buildSortedMap eS ds.leArr | throw s!"donor_le:{eS.size}!={ds.leArr.size}"
  let some p1Map := buildSortedMap oS ds.p1Arr | throw s!"donor_o:{oS.size}!={ds.p1Arr.size}"
  let some p2Map := buildSortedMap oS ds.p2Arr | throw s!"donor_p2:{oS.size}!={ds.p2Arr.size}"
  pure { L := ds.L, cp := ds.cp, ptMode := ds.ptMode, pMap, lxMap, leMap, p1Map, p2Map }

def buildDonorMaps (ds : K4DonorSpec) : Option DonorMaps :=
  (buildDonorMapsDiag ds).toOption

/-! #### 8. Exact Gauge Evaluation, Used-Key Collection, & Streaming Slice Checker -/

@[inline] def evalFaceHi (dm : DonorMaps) (den : Int) (fs : FKey) (rawV : Int) : Option Int :=
  if fs.tag == tPAD then some rawV
  else do
    let p0 ← dm.pMap.getOpt fs.c0.v
    let p1 ← dm.pMap.getOpt fs.c1.v
    let p2 ← dm.pMap.getOpt fs.c2.v
    let c := min p0 (min p1 p2)
    some (rawV + upperPiRat c den)

@[inline] def evalBndHi (dm : DonorMaps) (den : Int) (sp : BSpec) (rawV : Int) : Option Int := do
  let pi ← dm.pMap.getOpt sp.bs.ou
  let pj ← dm.pMap.getOpt sp.bs.ov
  let c := min pi pj
  some (rawV + upperPiRat (-c) den)

def collectUsedSets (p : AutoParams) : FastSet FKey × FastSet BSpec :=
  let tauBnd := buildTauBnd p
  let tauAll := tauBnd ++ buildTauInt p
  let sigs := buildSigmas p
  let gbs := buildGbs p
  let isD1Prune := p.d == 1 && p.pruneD1
  let loK := p.degDMin
  let hiK := if p.degDMax > 0 then p.degDMax else min p.K p.degCap
  let activeTaus : Array VKey :=
    if !isD1Prune then tauBnd
    else
      let s := (List.range (hiK - loK + 1)).foldl (init := FastSet.empty 16) fun acc dt =>
        acc.add (mkV1 tD (min (loK + dt) p.degCap))
      s.toSorted cmpVKey
  let activeTau (t : VKey) : Bool :=
    if !isD1Prune then true else activeTaus.any (· == t)
  let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
  let singleMode := p.e1 + p.e2 == 1
  let addF (fs : FastSet FKey) (arr : Array FKey) := arr.foldl (init := fs) (·.add ·)
  let addSpecPat (bs : Array BBase) (pat : CutPat) (bSet : FastSet BSpec) : FastSet BSpec :=
    (List.range bs.size).foldl (init := bSet) fun st idx =>
      let (ck, ci, cj) := pat.specs[idx]!
      let oldB := bs[idx]!
      let nek := newOOEk oldB.ek ck p.ooCutSep ci cj
      st.add ⟨{ oldB with ek := nek }, ck, ci, cj⟩
  let f0 : FastSet FKey := FastSet.empty 1024
  let b0 : FastSet BSpec := FastSet.empty 64
  -- A1
  let (f1, b1) := sigs.foldl (init := (f0, b0)) fun st1 s =>
    if isD1Prune && s.xb != 0 then st1
    else if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then st1
    else gbs.foldl (init := st1) fun st2 gbP =>
      if p.a == 1 && s.isLp && gbP == 3 then st2
      else gbs.foldl (init := st2) fun st3 gbN =>
        if p.a == 1 && s.isLp && gbN == 3 then st3
        else if !tauBnd.any activeTau then st3
        else if p.a == 1 then
          let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
          let (allBs, pats) :=
            match padOpt with
            | some bp => ((bsL.push bp) ++ bsR, expandLpPats bsL.size bsR.size p.e1 p.e2)
            | none => (bsL, expandNormPats bsL.size p.e1 p.e2 1)
          let fs' := addF st3.1 fs
          let bs' := pats.foldl (init := st3.2) fun bS pat => addSpecPat allBs pat bS
          (fs', bs')
        else
          let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
          let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
          let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
          let pats := expandNormPats bs.size p.e1 p.e2 0
          let (fs', bs') := pats.foldl (init := (st3.1, st3.2)) fun (fS, bS) pat =>
            let (fS1, fsM) := (List.range bs.size).foldl (init := (fS, fs)) fun (ff, arr) idx =>
              let (ck, ci, cj) := pat.specs[idx]!
              let nek := newOOEk bs[idx]!.ek ck p.ooCutSep ci cj
              let arr' := if nek != bs[idx]!.ek then arr.set! idx (renameOOInSOO arr[idx]! bs[idx]!.ek nek) else arr
              (ff, arr')
            (addF fS1 fsM, addSpecPat bs pat bS)
          (fs', bs')
  -- A2 & A2_psi
  let f2 := if isD1Prune then f1 else
    sigs.foldl (init := f1) fun fs1 s =>
      if s.xb == 0 then fs1
      else tauBnd.foldl (init := fs1) fun fs2 tL =>
        tauBnd.foldl (init := fs2) fun fs3 tR =>
          if s.xb == 1 then fs3.add (mkSDDFace p s tL tR tSD_L tSD_R)
          else
            ((fs3.add (mkSDDFace p s tL tR tSD_L tSD_M)).add (mkSDDFace p s tL tR tSD_M tSD_M)).add
              (mkSDDFace p s tL tR tSD_M tSD_R)
  -- A3
  let f3 := sigs.foldl (init := f2) fun fs1 s1 =>
    if isD1Prune && s1.xb != 0 then fs1
    else sigs.foldl (init := fs1) fun fs2 s2 =>
      if isD1Prune && s2.xb != 0 then fs2
      else if p.a == 1 && s1.isLp && s2.isLp then fs2
      else if p.no00 == 1 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then fs2
      else
        let ekSS := if p.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
        let fSSO := mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)
        tauBnd.foldl (init := fs2) fun fs3 tau =>
          if !activeTau tau then fs3
          else (fs3.add (mkDSSFace p s1 s2 tau ekSS)).add fSSO
  -- A3_ear
  let (f4, b4) := if p.allowS1 == 0 then (f3, b1) else
    sigs.foldl (init := (f3, b1)) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else if p.a == 1 && s1.isLp && s2.isLp then st2
        else if !tauBnd.any activeTau then st2
        else if p.a == 1 then
          let ekSS := ssKeyLp s1 s2
          let st3 := (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
            let sT : DPState := ⟨false, 0, gT, 0, 0⟩
            let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
            let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
            let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
            let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
            let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
            let (fFan, bFan, _, _) := sooFanLp sT s1.gbR s2.gbL
            let pats := expandNormPats bFan.size p.e1 p.e2 1
            let fs1 := addF sa.1 (#[fSSS, fL, fR] ++ fFan)
            let fs2 := tauBnd.foldl (init := fs1) fun fS tau =>
              if activeTau tau then fS.add (mkDSSFace p s1 s2 tau ekSS) else fS
            let bs1 := pats.foldl (init := sa.2) fun bS pat => addSpecPat bFan pat bS
            (fs2, bs1)
          if s1.isLp || s2.isLp then st3
          else (List.range (p.gLpMax + 1)).foldl (init := st3) fun sa gL =>
            (List.range (p.gLpMax + 1 - gL)).foldl (init := sa) fun sb gR =>
              if 1 + gL + gR > p.s1gMax + 1 && p.e1 == 0 && p.e2 == 0 then sb
              else
                let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
                let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
                let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
                let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
                let (fsLf, bsL, padOpt, bsR) := sooFanLp sT s1.gbR s2.gbL
                let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                let pats := expandLpPats bsL.size bsR.size p.e1 p.e2
                let fs1 := addF sb.1 (#[fSSS, fL, fR] ++ fsLf)
                let fs2 := tauBnd.foldl (init := fs1) fun fS tau =>
                  if activeTau tau then fS.add (mkDSSFace p s1 s2 tau ekSS) else fS
                let bs1 := pats.foldl (init := sb.2) fun bS pat => addSpecPat allBs pat bS
                (fs2, bs1)
        else (List.range (min p.gMax p.s1gMax + 1)).foldl (init := st2) fun sa gT =>
          if p.reg == 0 && gT < 1 then sa
          else
            let sh := buildEar1StdShape p s1 s2 gT
            let pats := expandNormPats sh.bsBase.size p.e1 p.e2 0
            let fs1 := tauBnd.foldl (init := sa.1) fun fS tau =>
              if activeTau tau then fS.add (mkDSSFace p s1 s2 tau sh.ekSS) else fS
            let (fs2, bs1) := pats.foldl (init := (fs1, sa.2)) fun (fS, bS) pat =>
              let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                let (ck, ci, cj) := pat.specs[idx]!
                let nek := newOOEk sh.bsBase[idx]!.ek ck p.ooCutSep ci cj
                if nek != sh.bsBase[idx]!.ek then arr.set! (3 + idx) (renameOOInSOO arr[3 + idx]! sh.bsBase[idx]!.ek nek)
                else arr
              (addF fS fsM, addSpecPat sh.bsBase pat bS)
            (fs2, bs1)
  -- A3_ear2
  let (f5, b5) := if p.maxC2 == 0 then (f4, b4) else
    sigs.foldl (init := (f4, b4)) fun st1 s1 =>
      if isD1Prune && s1.xb != 0 then st1
      else sigs.foldl (init := st1) fun st2 s2 =>
        if isD1Prune && s2.xb != 0 then st2
        else if !tauBnd.any activeTau then st2
        else #[t2L, t2R].foldl (init := st2) fun st3 kindTag =>
          (List.range p.gMax).foldl (init := st3) fun st4 dgT =>
            let gT := 1 + dgT
            let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
            (List.range (gMHi + 1)).foldl (init := st4) fun st5 gM =>
              let sh := buildEar2Shape p s1 s2 kindTag gT gM
              let fs1 := tauBnd.foldl (init := st5.1) fun fS tau =>
                if activeTau tau then fS.add (mkDSSFace p s1 s2 tau sh.ekRoot) else fS
              if p.factoredC6 == 1 then
                let fs2 := addF fs1 sh.fsBase
                let bs1 := sh.bsBase.foldl (init := st5.2) fun bS b =>
                  if p.e1 == 0 && p.e2 == 0 then bS.add ⟨b, 0, 0, 0⟩
                  else #[0, 1, 2].foldl (init := bS) fun bS1 kd =>
                    if (kd == 1 && p.e1 == 0) || (kd == 2 && p.e2 == 0) then bS1
                    else
                      let be : Int := if kd > 0 then 1 else 0
                      #[0, 1].foldl (init := bS1) fun bS2 bp =>
                        if singleMode && be == 1 && bp == 1 then bS2
                        else #[0, 1].foldl (init := bS2) fun bS3 bn =>
                          if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then bS3
                          else bS3.add ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩
                (fs2, bs1)
              else
                let pats := expandNormPats sh.bsBase.size p.e1 p.e2 0
                pats.foldl (init := (fs1, st5.2)) fun (fS, bS) pat =>
                  let fsM := (List.range sh.bsBase.size).foldl (init := sh.fsBase) fun arr idx =>
                    let (ck, ci, cj) := pat.specs[idx]!
                    let nek := newOOEk sh.bsBase[idx]!.ek ck p.ooCutSep ci cj
                    if nek != sh.bsBase[idx]!.ek then arr.set! (5 + idx) (renameOOInSOO arr[5 + idx]! sh.bsBase[idx]!.ek nek)
                    else arr
                  (addF fS fsM, addSpecPat sh.bsBase pat bS)
  -- cond_B
  let f6 := if (p.a == 1 && p.fHi < 1) || isD1Prune then f5 else
    (List.range tauAll.size).foldl (init := f5) fun fs1 i0 =>
      (List.range (tauAll.size - i0)).foldl (init := fs1) fun fs2 di1 =>
        let i1 := i0 + di1
        (List.range (tauAll.size - i1)).foldl (init := fs2) fun fs3 di2 =>
          let i2 := i1 + di2
          let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
          let f :=
            if p.a == 1 then
              let mkDD (a b : VKey) : Option EKey × Int :=
                let lo := if cmpVKey a b == .gt then b else a
                let hi := if cmpVKey a b == .gt then a else b
                (some (mkE2 tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if cmpVKey a b == .lt then 1 else -1)
              let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
              canonFKey tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
            else canonFKey tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
          fs3.add f
  -- int_core_by_f
  let f7 := if p.useIc == 0 then f6 else
    let kMax := (Int.ofNat p.K - p.kOff).toNat
    let kVals := if p.icLe == 1 then (List.range (kMax + 1)).toArray else #[kMax]
    (List.range (p.fHi - p.fLo + 1)).foldl (init := f6) fun fs1 df =>
      let fv := p.fLo + df
      kVals.foldl (init := fs1) fun fs2 kv =>
        (enumerateIC p fv kv).foldl (init := fs2) fun fs3 r => addF fs3 r.dddFs
  (f7, b5)


/-! #### 8a. Pure-`Init` Shard-Scoped `VoronoiK2`-Verified Upper-Bound Table -/

structure K2FaceKey where
  den : Int
  p0 : Int
  l0 : Int
  m0 : Int
  p1 : Int
  l1 : Int
  m1 : Int
  p2 : Int
  l2 : Int
  m2 : Int
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpK2FaceKey (a b : K2FaceKey) : Ordering :=
  cmpThen (cmpInt a.den b.den) <|
  cmpThen (cmpInt a.p0 b.p0) <| cmpThen (cmpInt a.l0 b.l0) <| cmpThen (cmpInt a.m0 b.m0) <|
  cmpThen (cmpInt a.p1 b.p1) <| cmpThen (cmpInt a.l1 b.l1) <| cmpThen (cmpInt a.m1 b.m1) <|
  cmpThen (cmpInt a.p2 b.p2) <| cmpThen (cmpInt a.l2 b.l2) (cmpInt a.m2 b.m2)

structure K2PadKey where
  den : Int
  p0 : Int
  p1 : Int
  p2 : Int
  lx0 : Int
  lx1 : Int
  lx2 : Int
  le0 : Int
  le1 : Int
  le2 : Int
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpK2PadKey (a b : K2PadKey) : Ordering :=
  cmpThen (cmpInt a.den b.den) <|
  cmpThen (cmpInt a.p0 b.p0) <| cmpThen (cmpInt a.p1 b.p1) <| cmpThen (cmpInt a.p2 b.p2) <|
  cmpThen (cmpInt a.lx0 b.lx0) <| cmpThen (cmpInt a.lx1 b.lx1) <| cmpThen (cmpInt a.lx2 b.lx2) <|
  cmpThen (cmpInt a.le0 b.le0) <| cmpThen (cmpInt a.le1 b.le1) (cmpInt a.le2 b.le2)

structure K2BndKey where
  uNum : Int
  uDen : Int
  den : Int
  flag : Nat
  L : Int
  pi : Int
  pj : Int
  lx : Int
  le : Int
  p1i : Int
  p1j : Int
  p2i : Int
  p2j : Int
  wi : Int
  wj : Int
  deriving DecidableEq, BEq, Hashable, Inhabited

def cmpK2BndKey (a b : K2BndKey) : Ordering :=
  cmpThen (cmpInt a.uNum b.uNum) <| cmpThen (cmpInt a.uDen b.uDen) <|
  cmpThen (cmpInt a.den b.den) <| cmpThen (cmpNat a.flag b.flag) <|
  cmpThen (cmpInt a.L b.L) <| cmpThen (cmpInt a.pi b.pi) <| cmpThen (cmpInt a.pj b.pj) <|
  cmpThen (cmpInt a.lx b.lx) <| cmpThen (cmpInt a.le b.le) <|
  cmpThen (cmpInt a.p1i b.p1i) <| cmpThen (cmpInt a.p1j b.p1j) <|
  cmpThen (cmpInt a.p2i b.p2i) <| cmpThen (cmpInt a.p2j b.p2j) <|
  cmpThen (cmpInt a.wi b.wi) (cmpInt a.wj b.wj)

structure K2HintTable where
  shift : Nat
  faceHints : Array Int
  padHints : Array Int
  bndHints : Array Int
  deriving Inhabited

def decodeK2HintTable (data : Array Int) : Option K2HintTable := do
  let (sh, p0) ← readNat data 0
  if sh > 48 then none else
  let (fH, p1) ← readIntArray data p0
  let (pH, p2) ← readIntArray data p1
  let (bH, p3) ← readIntArray data p2
  if p3 != data.size then none else
  some { shift := sh, faceHints := fH, padHints := pH, bndHints := bH }

structure K2VerifiedCache where
  faceMap : FastMap K2FaceKey
  padMap : FastMap K2PadKey
  bndMap : FastMap K2BndKey
  shift : Nat := 0
  tamperDelta : Int := 0
  nFaceVer : Nat := 0
  nPadVer : Nat := 0
  nBndVer : Nat := 0
  nFaceRetry : Nat := 0
  nPadRetry : Nat := 0
  nBndRetry : Nat := 0
  nFaceLookups : Nat := 0
  nBndLookups : Nat := 0

@[inline] def sort3Key (a b c : Int × Int × Int) : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) :=
  let le (x y : Int × Int × Int) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))
  let (a, b) := if le a b then (a, b) else (b, a)
  let (b, c) := if le b c then (b, c) else (c, b)
  let (a, b) := if le a b then (a, b) else (b, a)
  (a, b, c)

@[inline] def mkK2FaceKey (dm : DonorMaps) (den : Int) (fs : FKey) : Option (Int × K2FaceKey) := do
  let p0 ← dm.pMap.getOpt fs.c0.v
  let p1 ← dm.pMap.getOpt fs.c1.v
  let p2 ← dm.pMap.getOpt fs.c2.v
  let lm (c : FCorner) : Option (Int × Int) :=
    match c.e with
    | none => some (0, 0)
    | some ek =>
      if c.sgn == 0 then some (0, 0)
      else do
        let lx ← dm.lxMap.getOpt ek
        let le ← dm.leMap.getOpt ek
        some (c.sgn * lx, c.sgn * le)
  let (l0, m0) ← lm fs.c0
  let (l1, m1) ← lm fs.c1
  let (l2, m2) ← lm fs.c2
  let c := min p0 (min p1 p2)
  let (t0, t1, t2) := sort3Key (p0 - c, l0, m0) (p1 - c, l1, m1) (p2 - c, l2, m2)
  some (c, {
    den,
    p0 := t0.1, l0 := t0.2.1, m0 := t0.2.2,
    p1 := t1.1, l1 := t1.2.1, m1 := t1.2.2,
    p2 := t2.1, l2 := t2.2.1, m2 := t2.2.2
  })

@[inline] def mkK2PadKey (dm : DonorMaps) (den : Int) (fs : FKey) : Option K2PadKey := do
  let p0 ← dm.pMap.getOpt fs.c0.v
  let p1 ← dm.pMap.getOpt fs.c1.v
  let p2 ← dm.pMap.getOpt fs.c2.v
  let lm (c : FCorner) : Option (Int × Int) :=
    match c.e with
    | none => some (0, 0)
    | some ek =>
      if c.sgn == 0 then some (0, 0)
      else do
        let lx ← dm.lxMap.getOpt ek
        let le ← dm.leMap.getOpt ek
        some (c.sgn * lx, c.sgn * le)
  let (lx0, le0) ← lm fs.c0
  let (lx1, le1) ← lm fs.c1
  let (lx2, le2) ← lm fs.c2
  some { den, p0, p1, p2, lx0, lx1, lx2, le0, le1, le2 }

@[inline] def mkK2BndKey (bun : K4RawBundle) (dm : DonorMaps) (sp : BSpec) : Option (Int × K2BndKey) := do
  let pi ← dm.pMap.getOpt sp.bs.ou
  let pj ← dm.pMap.getOpt sp.bs.ov
  let lx ← dm.lxMap.getOpt sp.bs.ek
  let le ← dm.leMap.getOpt sp.bs.ek
  let p1i ← dm.p1Map.getOpt sp.bs.ou
  let p1j ← dm.p1Map.getOpt sp.bs.ov
  let p2i ← dm.p2Map.getOpt sp.bs.ou
  let p2j ← dm.p2Map.getOpt sp.bs.ov
  let c := min pi pj
  let flag :=
    if sp.bs.isLeaf == 1 then (if dm.ptMode == 4 then 4 else 3)
    else if sp.ck == 2 then 2
    else if sp.ck == 1 then 1
    else 0
  some (c, {
    uNum := bun.uNum, uDen := bun.uDen, den := bun.den, flag,
    L := dm.L + c, pi := pi - c, pj := pj - c, lx, le,
    p1i, p1j, p2i, p2j, wi := sp.ci * dm.cp, wj := sp.cj * dm.cp
  })

@[inline] def toFaceSpec (k : K2FaceKey) : FaceSpec :=
  let dn := k.den.toNat
  { p0 := mkRat k.p0 dn, p1 := mkRat k.p1 dn, p2 := mkRat k.p2 dn,
    l0 := mkRat k.l0 dn, l1 := mkRat k.l1 dn, l2 := mkRat k.l2 dn,
    m0 := mkRat k.m0 dn, m1 := mkRat k.m1 dn, m2 := mkRat k.m2 dn,
    ordered := false }

@[inline] def toPadSpec (k : K2PadKey) (ccw : Bool) : PadSpec :=
  let dn := k.den.toNat
  { pP := mkRat k.p0 dn, pA := mkRat k.p1 dn, pD := mkRat k.p2 dn,
    lxAD := mkRat k.lx0 dn, leAD := mkRat k.le0 dn,
    lxD := mkRat k.lx1 dn, leD := mkRat k.le1 dn,
    lxA := mkRat k.lx2 dn, leA := mkRat k.le2 dn, ccw }

@[inline] def toBoundarySpec (k : K2BndKey) : BoundarySpec :=
  let dn := k.den.toNat
  let (enf, cm, lm2) :=
    if k.flag == 4 then (false, 4, 16)
    else if k.flag == 3 then (false, 2, 16)
    else if k.flag == 2 then (false, 4, 4)
    else if k.flag == 1 then (false, 2, 4)
    else (true, 0, 4)
  { qNum := k.uDen, qDen := k.uNum,
    L := mkRat k.L dn, pi := mkRat k.pi dn, pj := mkRat k.pj dn,
    lx := mkRat k.lx dn, le := mkRat k.le dn,
    p1i := mkRat k.p1i dn, p1j := mkRat k.p1j dn,
    p2i := mkRat k.p2i dn, p2j := mkRat k.p2j dn,
    wi := mkRat k.wi dn, wj := mkRat k.wj dn,
    enforceLo := enf, cutMult := cm, lMaxSq := mkRat lm2 1 }

@[inline] def sliceAutoParams (bun : K4RawBundle) (sl : K4RawSlice) : AutoParams := {
  B := sl.B, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
  gMax := sl.gMax, gLpMax := sl.gLpMax, s1gMax := sl.s1gMax, degCap := sl.degCap,
  reg := sl.reg, allowS1 := sl.allowS1, fLo := sl.fLo, fHi := sl.fHi,
  degDMin := sl.degDMin, degDMax := sl.degDMax, maxD4 := sl.maxD4,
  twoD4AdjGe8 := sl.twoD4AdjGe8, maxC2 := sl.maxC2, maxMp := sl.maxMp,
  etp := sl.etp, ees := sl.ees, e2tp := sl.e2tp, e2es := sl.e2es,
  useIc := sl.useIc, kOff := sl.kOff, icLe := sl.icLe,
  ooCutSep := sl.ooCutSep, no00 := sl.no00, mTauMode := sl.mTauMode,
  gThrPrice := sl.gThrPrice, factoredC6 := sl.factoredC6, exclCore := sl.exclCore,
  pruneD1 := (bun.kind != 103)
}

/-- Collect all unique canonical K2 query keys across a batch of K4 bundles in a shard. -/
def collectShardK2Keys (buns : Array K4RawBundle) : Except String (Array K2FaceKey × Array K2PadKey × Array K2BndKey) := do
  let mut fSet : FastSet K2FaceKey := FastSet.empty 16384
  let mut pSet : FastSet K2PadKey := FastSet.empty 128
  let mut bSet : FastSet K2BndKey := FastSet.empty 2048
  for bun in buns do
    let dms ← bun.donors.mapM buildDonorMapsDiag
    for sl in bun.slices do
      if h : sl.pid < dms.size then
        let dm := dms[sl.pid]
        let p := sliceAutoParams bun sl
        let (fRawSet, bRawSet) := collectUsedSets p
        for fk in fRawSet.items do
          if fk.tag == tPAD then
            let some kp := mkK2PadKey dm bun.den fk | throw "pad_key_shard"
            pSet := pSet.add kp
          else
            let some (_, kf) := mkK2FaceKey dm bun.den fk | throw "face_key_shard"
            fSet := fSet.add kf
        for bk in bRawSet.items do
          let some (_, kb) := mkK2BndKey bun dm bk | throw "bnd_key_shard"
          bSet := bSet.add kb
      else throw "bad_pid_shard"
  pure (fSet.toSorted cmpK2FaceKey, pSet.toSorted cmpK2PadKey, bSet.toSorted cmpK2BndKey)

/-- Verify 100% of every quantized K2 upper-bound hint using `VoronoiK2` online at exact `S = 2^64`.
Every single face, pad (both CCW & CW), and boundary hint is independently certified. -/
@[noinline] def verifyShardK2Hints (buns : Array K4RawBundle) (hints : K2HintTable) : Except String K2VerifiedCache := do
  if hints.shift > 48 then throw "bad_k2_shift"
  let (fKeys, pKeys, bKeys) ← collectShardK2Keys buns
  if fKeys.size != hints.faceHints.size || pKeys.size != hints.padHints.size || bKeys.size != hints.bndHints.size then
    throw s!"k2_hint_sz:f={fKeys.size}!={hints.faceHints.size},p={pKeys.size}!={hints.padHints.size},b={bKeys.size}!={hints.bndHints.size}"
  let sh := hints.shift
  let mult : Int := (1 : Int) <<< sh
  let mut fVals : Array Int := Array.emptyWithCapacity fKeys.size
  let mut fRetry := 0
  for i in [0:fKeys.size] do
    if h : i < fKeys.size then
      let k := fKeys[i]
      let raw : Int := hints.faceHints[i]! * mult
      let sp := toFaceSpec k
      if autoCheckFace sp raw 60 then
        fVals := fVals.push raw
      else if autoCheckFaceBudget sp raw 120 262144 then
        fRetry := fRetry + 1
        fVals := fVals.push raw
      else
        throw s!"k2_face_fail[{i}]"
  let mut pVals : Array Int := Array.emptyWithCapacity pKeys.size
  let mut pRetry := 0
  for i in [0:pKeys.size] do
    if h : i < pKeys.size then
      let k := pKeys[i]
      let raw : Int := hints.padHints[i]! * mult
      let spT := toPadSpec k true
      let spF := toPadSpec k false
      if autoCheckPad spT raw 60 && autoCheckPad spF raw 60 then
        pVals := pVals.push raw
      else if autoCheckPadBudget spT raw 96 65536 && autoCheckPadBudget spF raw 96 65536 then
        pRetry := pRetry + 1
        pVals := pVals.push raw
      else
        throw s!"k2_pad_fail[{i}]"
  let mut bVals : Array Int := Array.emptyWithCapacity bKeys.size
  let mut bRetry := 0
  for i in [0:bKeys.size] do
    if h : i < bKeys.size then
      let k := bKeys[i]
      let raw : Int := hints.bndHints[i]! * mult
      let sp := toBoundarySpec k
      if autoCheckBoundary sp raw 60 then
        bVals := bVals.push raw
      else if autoCheckBoundaryBudget sp raw 96 65536 then
        bRetry := bRetry + 1
        bVals := bVals.push raw
      else
        throw s!"k2_bnd_fail[{i}] flag={k.flag}"
  let some faceMap := buildSortedMap fKeys fVals | throw "k2_fmap"
  let some padMap := buildSortedMap pKeys pVals | throw "k2_pmap"
  let some bndMap := buildSortedMap bKeys bVals | throw "k2_bmap"
  pure {
    faceMap, padMap, bndMap, shift := sh,
    nFaceVer := fKeys.size, nPadVer := pKeys.size, nBndVer := bKeys.size,
    nFaceRetry := fRetry, nPadRetry := pRetry, nBndRetry := bRetry
  }

@[inline] def lookupFaceVerified (cache : K2VerifiedCache) (dm : DonorMaps) (den : Int) (fs : FKey) : Except String Int := do
  if fs.tag == tPAD then
    let some k := mkK2PadKey dm den fs | throw "pad_key"
    let some raw := cache.padMap.getOpt k | throw "pad_miss"
    pure (raw + cache.tamperDelta)
  else
    let some (c, k) := mkK2FaceKey dm den fs | throw "face_key"
    let some raw := cache.faceMap.getOpt k | throw "face_miss"
    pure (raw + cache.tamperDelta + upperPiRat c den)

@[inline] def lookupBndVerified (cache : K2VerifiedCache) (bun : K4RawBundle) (dm : DonorMaps) (sp : BSpec) : Except String Int := do
  let some (c, k) := mkK2BndKey bun dm sp | throw "bnd_key"
  let some raw := cache.bndMap.getOpt k | throw "bnd_miss"
  pure (raw + cache.tamperDelta + upperPiRat (-c) bun.den)

/-! #### 9. Pure Streaming Verification of One K4 Slice -/

structure OnlineStats where
  nEdges : Nat := 0
  nPsiBlks : Nat := 0
  nPsiIneqs : Nat := 0
  nFc6Caps : Nat := 0
  nFc6Taus : Nat := 0
  nCoreRows : Nat := 0
  deriving Inhabited

@[inline] def mAlphaIndex (p : AutoParams) (tau : VKey) (xb0 : Nat) : Nat :=
  if p.mTauMode == 1 && tau.tag == tD && 4 ≤ tau.a0 && tau.a0 ≤ p.degCap then
    (tau.a0 - 4) * 2 + xb0
  else 0

@[inline] def mAlphaAdmissible (_degCap : Nat) (ai : Nat) (r : ICRow) : Bool :=
  let tauDeg := 4 + ai / 2
  let reqT := if ai % 2 == 1 then 2 else 1
  (List.range r.taus.size).any fun i =>
    let tv := r.taus.getD i default
    tv.tag == tD && tv.a0 == tauDeg && reqT ≤ r.tVec.getD i 0

@[inline] def getF (hMap : FastMap FKey) (f : FKey) : Option Int := hMap.getOpt f
@[inline] def getB (cMap : FastMap BSpec) (b : BSpec) : Option Int := cMap.getOpt b

@[inline] def sumFArr (hMap : FastMap FKey) (arr : Array FKey) : Option Int :=
  let rec go (i : Nat) (acc : Int) : Option Int :=
    if h : i < arr.size then
      match hMap.getOpt arr[i] with
      | none => none
      | some v => go (i + 1) (acc + v)
    else some acc
  termination_by arr.size - i
  go 0 0

@[inline] def sumBPat (cMap : FastMap BSpec) (ooCutSep : Nat) (bs : Array BBase) (pat : CutPat) : Option Int :=
  let rec go (i : Nat) (acc : Int) : Option Int :=
    if h : i < bs.size then
      let (ck, ci, cj) := pat.specs[i]!
      let nek := newOOEk bs[i].ek ck ooCutSep ci cj
      match cMap.getOpt ⟨{ bs[i] with ek := nek }, ck, ci, cj⟩ with
      | none => none
      | some v => go (i + 1) (acc + v)
    else some acc
  termination_by bs.size - i
  go 0 0

@[inline] def sumFArrOO (hMap : FastMap FKey) (ooCutSep off : Nat) (fs : Array FKey) (bs : Array BBase) (pat : CutPat) : Option Int :=
  if ooCutSep == 0 then sumFArr hMap fs
  else
    let rec go (i : Nat) (acc : Int) : Option Int :=
      if h : i < fs.size then
        let fk :=
          if off ≤ i && i - off < bs.size then
            let idx := i - off
            let (ck, ci, cj) := pat.specs[idx]!
            let oldB := bs[idx]!
            let nek := newOOEk oldB.ek ck ooCutSep ci cj
            if nek != oldB.ek then renameOOInSOO fs[i] oldB.ek nek else fs[i]
          else fs[i]
        match hMap.getOpt fk with
        | none => none
        | some v => go (i + 1) (acc + v)
      else some acc
    termination_by fs.size - i
    go 0 0

@[inline] def scaleFla (v denF : Int) : Int := fdivPos (v * S) denF

structure SliceCtx where
  kind : Nat
  nTarget : Nat
  den : Int
  L : Int
  B : Nat
  BFull : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  sMin : Nat
  exactS : Bool
  allowS1 : Bool
  maxC2 : Bool
  fLo : Nat
  fHi : Nat
  useN3 : Bool
  useIc : Bool
  kOff : Int
  no00 : Bool
  mTau : Bool
  gThr : Nat
  mOrig : Nat
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  dCore : Array Int
  M : Int
  mAlpha : Array Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  X : Array Int
  Y : Array Int
  Z : Array Int
  halfNeg : Int
  negInf : Int
  nPB : Nat
  nQ : Nat
  nT : Nat
  nP : Nat
  pairs : Array (Nat × Nat)

@[inline] def fc6StepFloor (g : Nat) (halfNeg : Int) : Int :=
  halfNeg / ((g : Int) + 1) + 1

def fc6EdgeWNoUnderflow (g : Nat) (halfNeg : Int)
    (edgeW : Array (Array (Array (Array Int)))) : Bool :=
  let wMin := fc6StepFloor g halfNeg
  halfNeg ≤ -((g : Int) + 1) &&
  allIdx g fun i =>
    allIdx 3 fun kd =>
      allIdx 2 fun bp =>
        allIdx 2 fun bn =>
          let w := fc6GetW edgeW i kd bp bn (halfNeg * 2)
          w ≤ halfNeg || wMin ≤ w

def checkHeaderGuards (c : SliceCtx) : Bool :=
  let kindOk :=
    if c.kind == 101 then c.B == c.BFull
    else if c.kind == 102 then c.B == c.BFull && c.useIc
    else if c.kind == 103 then c.mOrig == 3 && c.a == 1 && c.e2 == 0 && c.B + 1 == c.BFull && c.K + c.d + c.a + c.BFull == c.nTarget
    else false
  0 < c.den && 1 ≤ c.d && c.a ≤ 1 && c.a + c.e1 + 2 * c.e2 ≤ c.B && c.fLo ≤ c.fHi && c.sMin ≤ 2 &&
  kindOk &&
  (if c.d == 1 then c.fLo == 0 && c.fHi == 0 && !c.useIc else true) &&
  (if c.no00 then !c.allowS1 && !c.maxC2 && c.a == 0 && c.e2 == 0 && c.e1 ≤ 2 else true) &&
  (if c.mTau then c.useIc && c.e1 == 1 && c.e2 == 0 && c.a == 0 && !c.maxC2 && c.M == 0 && !c.mAlpha.isEmpty else c.mAlpha.isEmpty) &&
  0 ≤ c.mu2Lo && 0 ≤ c.mu2Hi && 0 ≤ c.mu3Lo && 0 ≤ c.mu3Hi &&
  (if c.exactS then c.sMin == 1 else 0 ≤ c.lamEar) &&
  (if c.gThr == 0 then c.lamG == 0 else 0 ≤ c.lamG) &&
  (if c.maxC2 then true else c.M2 == 0) &&
  (if c.e1 == 0 then c.M == 0 else true) &&
  (if c.a == 0 then c.Leaf == 0 else true) &&
  (if c.e2 == 0 then c.Me2 == 0 else true) &&
  (if 0 < c.mu3Lo || 0 < c.mu3Hi then c.useN3 else true) &&
  (if 0 < c.mu2Lo || 0 < c.mu2Hi || 0 < c.mu3Lo || 0 < c.mu3Hi then 2 ≤ c.d else true) &&
  (if c.useIc then 0 ≤ c.kOff && c.kOff ≤ 4 && c.fHi - c.fLo + 1 ≤ c.dCore.size else true)

def checkBudget (c : SliceCtx) : Bool :=
  let b0 : Int := Int.ofNat c.B - Int.ofNat c.a - Int.ofNat c.e1 - 2 * Int.ofNat c.e2
  let neg2PiL := upperPiRat (-2 * c.L) c.den
  allIdx (c.fHi - c.fLo + 1) fun df =>
    let fv := c.fLo + df
    let coreRhs :=
      if c.useIc then c.dCore.getD df 0
      else (if 0 < c.fHi then Int.ofNat fv * c.Fd else 0) + Int.ofNat c.d * c.Dd
    let mTerm := if c.mTau then 0 else Int.ofNat c.e1 * c.M
    let c2Term := if c.maxC2 then c.M2 else 0
    Int.ofNat c.K * c.A + b0 * c.Bp + (2 * Int.ofNat c.d - 2 - Int.ofNat fv) * c.Cs +
      coreRhs + mTerm + Int.ofNat c.a * c.Leaf + Int.ofNat c.e2 * c.Me2 + c2Term -
      Int.ofNat c.sMin * c.lamEar - c.lamG + neg2PiL < 0

/-- Pure-`Init` online K4 slice checker reading costs ONLY from a `VoronoiK2`-verified cache. -/
@[noinline] def checkK4OnlineSliceDiag (cache : K2VerifiedCache) (bun : K4RawBundle) (sl : K4RawSlice) (pot : K4PotSlice)
    (bFullOverride : Option Nat := none) : Except String OnlineStats := do
  if sl.brGuard != 0 || sl.nu != 0 then throw "br_or_nu"
  let dm ← buildDonorMapsDiag bun.donors[sl.pid]!
  let p : AutoParams := {
    B := sl.B, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
    gMax := sl.gMax, gLpMax := sl.gLpMax, s1gMax := sl.s1gMax, degCap := sl.degCap,
    reg := sl.reg, allowS1 := sl.allowS1, fLo := sl.fLo, fHi := sl.fHi,
    degDMin := sl.degDMin, degDMax := sl.degDMax, maxD4 := sl.maxD4,
    twoD4AdjGe8 := sl.twoD4AdjGe8, maxC2 := sl.maxC2, maxMp := sl.maxMp,
    etp := sl.etp, ees := sl.ees, e2tp := sl.e2tp, e2es := sl.e2es,
    useIc := sl.useIc, kOff := sl.kOff, icLe := sl.icLe,
    ooCutSep := sl.ooCutSep, no00 := sl.no00, mTauMode := sl.mTauMode,
    gThrPrice := sl.gThrPrice, factoredC6 := sl.factoredC6, exclCore := sl.exclCore,
    pruneD1 := (bun.kind != 103)
  }
  let nFic := if sl.useIc == 1 then sl.fHi - sl.fLo + 1 else 0
  let halfNeg : Int := -(10 ^ 27) / 2
  let negInf : Int := halfNeg * 2
  let pairs := getPairs sl.e1 sl.e2 sl.a
  let nP := pairs.size
  let tauBnd := buildTauBnd p
  let tauInt := buildTauInt p
  let sigs := buildSigmas p
  let gbs := buildGbs p
  let isD1Prune := sl.d == 1 && p.pruneD1
  let loK := sl.degDMin
  let hiK := if sl.degDMax > 0 then sl.degDMax else min sl.K sl.degCap
  let activeTaus : Array VKey :=
    if !isD1Prune then tauBnd
    else
      let s := (List.range (hiK - loK + 1)).foldl (init := FastSet.empty 16) fun acc dt =>
        acc.add (mkV1 tD (min (loK + dt) p.degCap))
      s.toSorted cmpVKey
  let activeTau (t : VKey) : Bool :=
    if !isD1Prune then true else activeTaus.any (· == t)
  let tauAll := if isD1Prune then activeTaus else tauBnd ++ tauInt
  let keptQBs : Array (DPState × VKey × Nat) :=
    sigs.foldl (init := #[]) fun a1 s =>
      if isD1Prune && s.xb != 0 then a1
      else tauBnd.foldl (init := a1) fun a2 t =>
        if !activeTau t then a2
        else gbs.foldl (init := a2) fun a3 gb => a3.push (s, t, gb)
  let nQ := keptQBs.size * nP
  let nPB := if sl.useN3 == 1 then 2 else 1
  let nT := if isD1Prune then (tauBnd.filter activeTau).size else tauBnd.size
  let bFull := bFullOverride.getD (sl.B + (if bun.kind == 103 then 1 else 0))
  let c : SliceCtx := {
    kind := bun.kind, nTarget := bun.nTarget, den := bun.den, L := dm.L,
    B := sl.B, BFull := bFull, K := sl.K, d := sl.d, e1 := sl.e1, a := sl.a, e2 := sl.e2,
    sMin := sl.sMin, exactS := sl.exactS == 1, allowS1 := sl.allowS1 == 1, maxC2 := sl.maxC2 == 1,
    fLo := sl.fLo, fHi := sl.fHi, useN3 := sl.useN3 == 1, useIc := sl.useIc == 1,
    kOff := sl.kOff, no00 := sl.no00 == 1, mTau := sl.mTauMode > 0, gThr := sl.gThrPrice,
    mOrig := if bun.kind == 103 then 3 else 0,
    A := scaleFla sl.A bun.denF, Bp := scaleFla sl.Bp bun.denF, Cs := scaleFla sl.Cs bun.denF,
    Fd := scaleFla sl.Fd bun.denF, Dd := scaleFla sl.Dd bun.denF,
    dCore := (sl.dCoreArr.extract 0 nFic).map (fun v => scaleFla v bun.denF),
    M := scaleFla sl.M bun.denF,
    mAlpha := sl.mAlphaArr.map (fun v => scaleFla v bun.denF),
    Leaf := scaleFla sl.Leaf bun.denF, Me2 := scaleFla sl.Me2 bun.denF, M2 := scaleFla sl.M2 bun.denF,
    lamEar := scaleFla sl.lamEar bun.denF, lamG := scaleFla sl.lamG bun.denF,
    mu2Lo := scaleFla sl.mu2Lo bun.denF, mu2Hi := scaleFla sl.mu2Hi bun.denF,
    mu3Lo := scaleFla sl.mu3Lo bun.denF, mu3Hi := scaleFla sl.mu3Hi bun.denF,
    X := sl.X.map (fun v => scaleFla v bun.denF),
    Y := sl.Y.map (fun v => scaleFla v bun.denF),
    Z := sl.Z.map (fun v => scaleFla v bun.denF),
    halfNeg, negInf, nPB, nQ, nT, nP, pairs
  }
  if !checkHeaderGuards c then throw "hdr_guard"
  if pot.nPB != nPB || pot.nQ != nQ || pot.nT != nT then throw s!"pot_dims:{pot.nPB}/{pot.nQ}/{pot.nT}!={nPB}/{nQ}/{nT}"
  let (fSet, bSet) := collectUsedSets p
  let fKeys := fSet.toSorted cmpFKey
  let bKeys := bSet.toSorted cmpBSpec
  let fShifted ← fKeys.mapM (lookupFaceVerified cache dm bun.den)
  let bShifted ← bKeys.mapM (lookupBndVerified cache bun dm)
  let some hMap := buildSortedMap fKeys fShifted | throw "hMap"
  let some cMap := buildSortedMap bKeys bShifted | throw "cMap"
  let some tauAllIdx := buildSortedMap tauAll ((List.range tauAll.size).toArray.map Int.ofNat) | throw "tauAllIdx"
  if !(keptQBs.size < 2 ^ 65) then throw "qbMap_cap"
  let qbMap : FastMap (DPState × VKey × Nat) :=
    (List.range keptQBs.size).foldl (init := FastMap.empty keptQBs.size) fun m i =>
      m.insertRaw keptQBs[i]! (Int.ofNat i)
  let getTauAllI (t : VKey) : Option Nat := (tauAllIdx.getOpt t).map Int.toNat
  let getQB (s : DPState) (t : VKey) (gb : Nat) : Option Nat := (qbMap.getOpt (s, t, gb)).map Int.toNat
  let getPTau (t : VKey) : Option Int := dm.pMap.getOpt t
  let mut st : OnlineStats := {}
  if !c.useIc then
    if (c.a == 0 || c.fHi ≥ 1) && !isD1Prune then
      let base := if 0 < c.fHi then c.Fd else c.Cs
      for i0 in [0:tauAll.size] do
        for i1 in [i0:tauAll.size] do
          for i2 in [i1:tauAll.size] do
            let t0 := tauAll[i0]!; let t1 := tauAll[i1]!; let t2 := tauAll[i2]!
            let f :=
              if c.a == 1 then
                let mkDD (a b : VKey) : Option EKey × Int :=
                  let lo := if cmpVKey a b == .gt then b else a
                  let hi := if cmpVKey a b == .gt then a else b
                  (some (mkE2 tDD (.vtx lo) (.vtx hi)), if a == b then 0 else if cmpVKey a b == .lt then 1 else -1)
                let (e0, s0) := mkDD t1 t2; let (e1, s1) := mkDD t2 t0; let (e2, s2) := mkDD t0 t1
                canonFKey tDDD ⟨t0, e0, s0⟩ ⟨t1, e1, s1⟩ ⟨t2, e2, s2⟩
              else canonFKey tDDD ⟨t0, none, 0⟩ ⟨t1, none, 0⟩ ⟨t2, none, 0⟩
            let some hv := getF hMap f | throw "condB_miss"
            if hv > base + c.Z.getD i0 0 + c.Z.getD i1 0 + c.Z.getD i2 0 then throw "condB"
    let condC :=
      if c.d == 1 then
        (List.range (hiK - loK + 1)).toArray.map fun dt =>
          let tv := loK + dt
          (mkV1 tD (min tv p.degCap), tv, 0, 0)
      else
        (legalTbrTuples c.d c.K p.degCap c.fHi).filterMap fun (tauRaw, tv, bv, rv) =>
          if tauRaw.tag == tD then
            if tauRaw.a0 < p.degDMin || (p.degDMax > 0 && tauRaw.a0 > p.degDMax) then none
            else some (tauRaw, tv, bv, rv)
          else
            if tauRaw.a0 < p.degDMin then none
            else
              let tc := capTau p.degCap tauRaw
              if (tauAllIdx.getOpt tc).isSome && (p.degDMax == 0 || tc.a0 ≤ p.degDMax) then
                some (tc, tv, bv, rv)
              else none
    for (tau, tv, bv, rv) in condC do
      let some ti := getTauAllI tau | throw "condC_ti"
      let some pt := getPTau tau | throw "condC_pt"
      let n23 := evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
      if upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
         2 * Int.ofNat bv * c.Y.getD ti 0 + Int.ofNat rv * c.Z.getD ti 0 + n23 > c.Dd then
        throw "condC"
  else
    let kMax := (Int.ofNat c.K - c.kOff).toNat
    let kVals := if p.icLe == 1 then (List.range (kMax + 1)).toArray else #[kMax]
    for df in [0:c.fHi - c.fLo + 1] do
      let fv := c.fLo + df
      let dc := c.dCore.getD df 0
      for kv in kVals do
        let rows := enumerateIC p fv kv
        for r in rows do
          let some fSum := sumFArr hMap r.dddFs | throw "ic_f"
          let mut lhs := fSum
          for i in [0:c.d] do
            let tau := r.taus[i]!
            let some ti := getTauAllI tau | throw "ic_ti"
            let some pt := getPTau tau | throw "ic_pt"
            let tv := r.tVec[i]!
            let bv := r.bVec[i]!
            let n23 := evalN23Term c.mu2Lo c.mu2Hi c.mu3Lo c.mu3Hi tv bv
            lhs := lhs + upperPiRat (-2 * pt) c.den + Int.ofNat tv * c.X.getD ti 0 +
              2 * Int.ofNat bv * c.Y.getD ti 0 + n23
          if c.mTau then
            for ai in [0:c.mAlpha.size] do
              if mAlphaAdmissible p.degCap ai r then
                if lhs + c.mAlpha.getD ai 0 > dc then throw "ic_mtau"
          else if lhs > dc then throw "ic_fail"
          st := { st with nCoreRows := st.nCoreRows + 1 }
  let psiSigs : Array DPState := if isD1Prune then #[] else sigs.filter (fun s => s.xb == 2)
  let svKeysSet : FastSet VKey := psiSigs.foldl (init := FastSet.empty 16) fun acc s =>
    acc.add (if c.a == 1 then s.sv else s.svStd)
  let svKeys := svKeysSet.toSorted cmpVKey
  if svKeys.size != pot.nBlk then throw s!"psi_blk:{svKeys.size}!={pot.nBlk}"
  let mut psiBlks : Array K4PsiBlock := Array.emptyWithCapacity svKeys.size
  let gScale := gScaleOfBits pot.gBits
  let mStride := if nT > 1 then nT * (nT - 1) else 0
  if svKeys.size > 0 then
    let mut feArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let mut meArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let mut leArr : Array (Array (Nat × Nat × Int)) := Array.replicate svKeys.size #[]
    let some skMap := buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) | throw "skMap"
    for s in psiSigs do
      let sk := if c.a == 1 then s.sv else s.svStd
      let bi := (skMap.getOpt sk).getD 0 |>.toNat
      for (stg, tagL, tagR) in #[(0, tSD_L, tSD_M), (1, tSD_M, tSD_M), (2, tSD_M, tSD_R)] do
        for u in [0:nT] do
          let tL := tauBnd[u]!
          let some tiL := getTauAllI tL | throw "psi_tiL"
          for v in [0:nT] do
            let tR := tauBnd[v]!
            let some tiR := getTauAllI tR | throw "psi_tiR"
            let f := mkSDDFace p s tL tR tagL tagR
            let some hv := getF hMap f | throw "psi_f"
            let w := hv - c.Cs - c.Y.getD tiL 0 - c.Y.getD tiR 0
            if stg == 0 then feArr := feArr.set! bi (feArr[bi]!.push (u, v, w))
            else if stg == 1 then meArr := meArr.set! bi (meArr[bi]!.push (u, v, w))
            else leArr := leArr.set! bi (leArr[bi]!.push (u, v, w))
    for bi in [0:svKeys.size] do
      let some blk := reconstructK4PsiBlock nT halfNeg pot.sent gScale pot.psiMnd (bi * mStride)
        feArr[bi]! meArr[bi]! leArr[bi]! | throw "psi_reconstruct"
      if !checkK4PsiBlock blk then throw "psi_check"
      psiBlks := psiBlks.push blk
      st := { st with nPsiBlks := st.nPsiBlks + 1, nPsiIneqs := st.nPsiIneqs + meArr[bi]!.size * nT }
  let some skToIdx := buildSortedMap svKeys ((List.range svKeys.size).toArray.map Int.ofNat) | throw "skToIdx"
  let some (pi0, pi2) := expandK4Pi02 pot | throw "expandPi02"
  let mut pi1 : Array Int := Array.replicate (nPB * nQ) negInf
  for s in sigs do
    if isD1Prune && s.xb != 0 then continue
    if p.reg == 0 && (if p.a == 1 then s.xb < 1 else s.g < 1) then continue
    let sv := if c.a == 1 then s.sv else s.svStd
    let some psv := dm.pMap.getOpt sv | throw "a1_psv"
    let svPi := upperPiRat (-2 * psv) c.den
    for gbP in gbs do
      if c.a == 1 && s.isLp && gbP == 3 then continue
      for gbN in gbs do
        if c.a == 1 && s.isLp && gbN == 3 then continue
        let (fsBase, bsAll, pats, gCnt, lfCnt) :=
          if c.a == 1 then
            let (fs, bsL, padOpt, bsR) := sooFanLp s gbP gbN
            match padOpt with
            | some bp => (fs, (bsL.push bp) ++ bsR, expandLpPats bsL.size bsR.size c.e1 c.e2, 1 + s.gL + s.gR, 1)
            | none => (fs, bsL, expandNormPats bsL.size c.e1 c.e2 1, s.g, 0)
          else
            let eL := soKeyStd (if s.g == 0 then tSO_ss else tSO_L) s.g (oSharedStd gbP s.gbStd)
            let eR := soKeyStd (if s.g == 0 then tSO_ss else tSO_R) s.g (oSharedStd s.gbStd gbN)
            let (fs, bs) := sooFanStd s.svStd s gbP gbN eL eR (soKeyStd tSO_in s.g)
            (fs, bs, expandNormPats bs.size c.e1 c.e2 0, s.g, 0)
        let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
        for pat in pats do
          let some fSum := sumFArrOO hMap p.ooCutSep 0 fsBase bsAll pat | throw "a1_f"
          let some bSum := sumBPat cMap p.ooCutSep bsAll pat | throw "a1_b"
          let pLi := pairIdxOf pairs pat.pL
          let pRi := pairIdxOf pairs pat.pR
          for tau in tauBnd do
            if !activeTau tau then continue
            let some _ := getTauAllI tau | throw "a1_ti"
            let some q1b := getQB s tau gbP | throw "a1_q1"
            let some q2b := getQB s tau gbN | throw "a1_q2"
            let mCost :=
              if c.mTau && pat.nc1 == 1 then
                c.mAlpha.getD (mAlphaIndex p tau (if s.xb == 0 then 1 else 0)) 0
              else Int.ofNat pat.nc1 * c.M
            let w := svPi + fSum + bSum + gBonus -
              (c.A + Int.ofNat gCnt * c.Bp + Int.ofNat lfCnt * c.Leaf + mCost + Int.ofNat pat.nc2 * c.Me2)
            let q1 := q1b * nP + pLi
            let q2 := q2b * nP + pRi
            for pb in [0:nPB] do
              let nv := pi0.getD (pb * nQ + q1) 0 + w
              if nv ≤ halfNeg then throw "a1_underflow"
              let idx1 := pb * nQ + q2
              let cur := pi1.getD idx1 negInf
              if cur ≤ halfNeg || cur < nv then pi1 := pi1.set! idx1 nv
              st := { st with nEdges := st.nEdges + 1 }
  for s in sigs do
    if isD1Prune && s.xb != 0 then continue
    let cxb0 := s.xb == 0
    let n2Pen := if cxb0 then c.mu2Lo - c.mu2Hi else 0
    for gbN in gbs do
      if c.a == 1 && s.isLp && gbN == 3 then continue
      if s.xb == 0 then
        for tau in tauBnd do
          if !activeTau tau then continue
          let some _ := getTauAllI tau | throw "a2_ti"
          let some qb := getQB s tau gbN | throw "a2_q"
          for pi in [0:nP] do
            let q := qb * nP + pi
            for pb in [0:nPB] do
              let p1v := pi1.getD (pb * nQ + q) negInf
              if halfNeg < p1v then
                let npb := if c.useN3 && cxb0 then 1 else 0
                let n3Pen := if c.useN3 && pb == 1 && cxb0 then c.mu3Lo - c.mu3Hi else 0
                if p1v + n2Pen + n3Pen > pi2.getD (npb * nQ + q) 0 then throw "a2_xb0"
              st := { st with nEdges := st.nEdges + 1 }
      else if s.xb == 1 then
        for tL in tauBnd do
          let some tiL := getTauAllI tL | throw "a2_tiL"
          let some q2b := getQB s tL gbN | throw "a2_q2"
          for tR in tauBnd do
            let some tiR := getTauAllI tR | throw "a2_tiR"
            let some q3b := getQB s tR gbN | throw "a2_q3"
            let some hv := getF hMap (mkSDDFace p s tL tR tSD_L tSD_R) | throw "a2_f"
            let w0 := hv - (c.Cs + c.Y.getD tiL 0 + c.Y.getD tiR 0)
            for pi in [0:nP] do
              let q2 := q2b * nP + pi; let q3 := q3b * nP + pi
              for pb in [0:nPB] do
                let p1v := pi1.getD (pb * nQ + q2) negInf
                if halfNeg < p1v then
                  if p1v + w0 > pi2.getD q3 0 then throw "a2_xb1"
                st := { st with nEdges := st.nEdges + 1 }
      else
        let sk := if c.a == 1 then s.sv else s.svStd
        let bi := (skToIdx.getOpt sk).getD 0 |>.toNat
        let blk := psiBlks[bi]!
        for u in [0:nT] do
          let some q2b := getQB s tauBnd[u]! gbN | throw "a2p_q2"
          for v in [0:nT] do
            let some q3b := getQB s tauBnd[v]! gbN | throw "a2p_q3"
            let dv := matGet blk.matD u v halfNeg
            if dv ≤ halfNeg then continue
            for pi in [0:nP] do
              let q2 := q2b * nP + pi; let q3 := q3b * nP + pi
              for pb in [0:nPB] do
                let p1v := pi1.getD (pb * nQ + q2) negInf
                if halfNeg < p1v then
                  if p1v + dv > pi2.getD q3 0 then throw "a2_xb2"
                st := { st with nEdges := st.nEdges + 1 }
  for s1 in sigs do
    if isD1Prune && s1.xb != 0 then continue
    for s2 in sigs do
      if isD1Prune && s2.xb != 0 then continue
      if c.a == 1 && s1.isLp && s2.isLp then continue
      if c.no00 && !s1.isLp && !s2.isLp && s1.xb == 0 && s2.xb == 0 && s1.g == 0 && s2.g == 0 then continue
      let ekSS := if c.a == 1 then ssKeyLp s1 s2 else ssKeyStd s1 s2
      let some ssoV := getF hMap (mkSSOFace p s1 s2 (if p.a == 1 then s1.gbR else s1.gbStd) (if p.a == 1 then s2.gbL else s2.gbStd)) | throw "a3_sso"
      for tau in tauBnd do
        if !activeTau tau then continue
        let some ti := getTauAllI tau | throw "a3_ti"
        let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3_dss"
        let w := dssV + ssoV - c.X.getD ti 0
        let some q3b := getQB s1 tau (if c.a == 1 then s2.gbL else s2.gbStd) | throw "a3_q3"
        let some q1b := getQB s2 tau (if c.a == 1 then s1.gbR else s1.gbStd) | throw "a3_q1"
        for pi in [0:nP] do
          let q3 := q3b * nP + pi; let q1 := q1b * nP + pi
          for pb in [0:nPB] do
            if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3"
            st := { st with nEdges := st.nEdges + 1 }
  if c.allowS1 then
    for s1 in sigs do
      if isD1Prune && s1.xb != 0 then continue
      for s2 in sigs do
        if isD1Prune && s2.xb != 0 then continue
        if c.a == 1 && s1.isLp && s2.isLp then continue
        if c.a == 1 then
          let ekSS := ssKeyLp s1 s2
          for gT in [0:min p.gMax p.s1gMax + 1] do
            let sT : DPState := ⟨false, 0, gT, 0, 0⟩
            let some psvT := dm.pMap.getOpt sT.sv | throw "a3e_psvT"
            let svPi := upperPiRat (-2 * psvT) c.den
            let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
            let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
            let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
            let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
            let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
            let (fFan, bFan, _, _) := sooFanLp sT s1.gbR s2.gbL
            let some baseF := sumFArr hMap (#[fSSS, fL, fR] ++ fFan) | throw "a3e_baseF"
            let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
            let pats := expandNormPats bFan.size c.e1 c.e2 1
            for pat in pats do
              let some bSum := sumBPat cMap p.ooCutSep bFan pat | throw "a3e_b"
              let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
              for tau in tauBnd do
                if !activeTau tau then continue
                let some ti := getTauAllI tau | throw "a3e_ti"
                let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3e_dss"
                let some q3b := getQB s1 tau sT.gbL | throw "a3e_q3"
                let some q1b := getQB s2 tau sT.gbR | throw "a3e_q1"
                let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                  (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                for pb in [0:nPB] do
                  if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3e_lp"
                  st := { st with nEdges := st.nEdges + 1 }
          if !s1.isLp && !s2.isLp then
            for gL in [0:p.gLpMax + 1] do
              for gR in [0:p.gLpMax + 1 - gL] do
                if 1 + gL + gR > p.s1gMax + 1 && c.e1 == 0 && c.e2 == 0 then continue
                let sT : DPState := ⟨true, 0, 0, gL, gR⟩
                let some psvT := dm.pMap.getOpt sT.sv | throw "a3elp_psv"
                let svPi := upperPiRat (-2 * psvT) c.den
                let oL := oSharedLp s1.gbR sT.gbL; let oR := oSharedLp sT.gbR s2.gbL
                let ekL := ssKeyLp s1 sT; let ekR := ssKeyLp sT s2
                let fSSS := canonFKey tSSS ⟨s1.sv, some ekR, 1⟩ ⟨sT.sv, some ekSS, -1⟩ ⟨s2.sv, some ekL, 1⟩
                let fL := canonFKey tSSO ⟨s1.sv, some (soKeyLp sT false oL), -1⟩ ⟨oL, some ekL, -1⟩ ⟨sT.sv, some (soKeyLp s1 true oL), 1⟩
                let fR := canonFKey tSSO ⟨sT.sv, some (soKeyLp s2 false oR), -1⟩ ⟨oR, some ekR, -1⟩ ⟨s2.sv, some (soKeyLp sT true oR), 1⟩
                let (fsLf, bsL, padOpt, bsR) := sooFanLp sT s1.gbR s2.gbL
                let allBs := match padOpt with | some bp => (bsL.push bp) ++ bsR | none => bsL
                let some baseF := sumFArr hMap (#[fSSS, fL, fR] ++ fsLf) | throw "a3elp_baseF"
                let gCnt := 1 + gL + gR
                let gBonus := if c.gThr > 0 && gCnt ≥ c.gThr then c.lamG else 0
                let pats := expandLpPats bsL.size bsR.size c.e1 c.e2
                for pat in pats do
                  let some bSum := sumBPat cMap p.ooCutSep allBs pat | throw "a3elp_b"
                  let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
                  for tau in tauBnd do
                    if !activeTau tau then continue
                    let some ti := getTauAllI tau | throw "a3elp_ti"
                    let some dssV := getF hMap (mkDSSFace p s1 s2 tau ekSS) | throw "a3elp_dss"
                    let some q3b := getQB s1 tau sT.gbL | throw "a3elp_q3"
                    let some q1b := getQB s2 tau sT.gbR | throw "a3elp_q1"
                    let w := svPi + dssV + baseF + bSum + c.lamEar + gBonus -
                      (c.X.getD ti 0 + c.A + Int.ofNat gCnt * c.Bp + c.Leaf + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2)
                    let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                    for pb in [0:nPB] do
                      if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3elp"
                      st := { st with nEdges := st.nEdges + 1 }
        else
          for gT in [0:min p.gMax p.s1gMax + 1] do
            if p.reg == 0 && gT < 1 then continue
            let sh := buildEar1StdShape p s1 s2 gT
            let some psvT := dm.pMap.getOpt sh.svT | throw "a3es_psv"
            let svPi := upperPiRat (-2 * psvT) c.den
            let gBonus := if c.gThr > 0 && gT ≥ c.gThr then c.lamG else 0
            let pats := expandNormPats sh.bsBase.size c.e1 c.e2 0
            for pat in pats do
              let some fSum := sumFArrOO hMap p.ooCutSep 3 sh.fsBase sh.bsBase pat | throw "a3es_f"
              let some bSum := sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3es_b"
              let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
              for tau in tauBnd do
                if !activeTau tau then continue
                let some ti := getTauAllI tau | throw "a3es_ti"
                let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekSS) | throw "a3es_dss"
                let some q3b := getQB s1 tau sh.gbT | throw "a3es_q3"
                let some q1b := getQB s2 tau sh.gbT | throw "a3es_q1"
                let mCost :=
                  if c.mTau && pat.nc1 == 1 then c.mAlpha.getD (mAlphaIndex p tau 0) 0
                  else Int.ofNat pat.nc1 * c.M
                let w := svPi + dssV + fSum + bSum + c.lamEar + gBonus -
                  (c.X.getD ti 0 + c.A + Int.ofNat gT * c.Bp + mCost + Int.ofNat pat.nc2 * c.Me2)
                let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                for pb in [0:nPB] do
                  if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3es"
                  st := { st with nEdges := st.nEdges + 1 }
  if c.maxC2 then
    let effMp := if p.maxMp > 0 then p.maxMp else 2 * p.gMax
    let singleMode := c.e1 + c.e2 == 1
    let mut fc6Memo : Array (Array Int × Array (Array Int)) := #[]
    for s1 in sigs do
      if isD1Prune && s1.xb != 0 then continue
      for s2 in sigs do
        if isD1Prune && s2.xb != 0 then continue
        for kindTag in #[t2L, t2R] do
          for gT in [1:p.gMax + 1] do
            let gMHi := min p.gMax (if gT ≤ effMp then effMp - gT else 0)
            for gM in [0:gMHi + 1] do
              let sh := buildEar2Shape p s1 s2 kindTag gT gM
              let some psvT := dm.pMap.getOpt sh.svT | throw "a3e2_psvT"
              let some psvM := dm.pMap.getOpt sh.svM | throw "a3e2_psvM"
              let svPi := upperPiRat (-2 * (psvT + psvM)) c.den
              let gCnt := gT + gM
              let gBonus := if c.gThr > 0 && (gT ≥ c.gThr || gM ≥ c.gThr) then c.lamG else 0
              if p.factoredC6 == 1 then
                let some fBase := sumFArr hMap sh.fsBase | throw "fc6_fBase"
                let mut edgeW : Array (Array (Array (Array Int))) := Array.emptyWithCapacity gCnt
                let mut sigEW : Array Int := #[Int.ofNat gCnt]
                for b in sh.bsBase do
                  let mut tbl : Array (Array (Array Int)) := Array.emptyWithCapacity 3
                  for kd in #[0, 1, 2] do
                    let mut m00 := negInf; let mut m01 := negInf; let mut m10 := negInf; let mut m11 := negInf
                    if !((kd == 1 && c.e1 == 0) || (kd == 2 && c.e2 == 0)) then
                      let be : Int := if kd > 0 then 1 else 0
                      let mPen := if kd == 1 then c.M else if kd == 2 then c.Me2 else 0
                      for bp in #[0, 1] do
                        if singleMode && be == 1 && bp == 1 then continue
                        for bn in #[0, 1] do
                          if singleMode && ((be == 1 && bn == 1) || (bp == 1 && bn == 1)) then continue
                          if c.e1 + c.e2 == 0 && (kd != 0 || bp != 0 || bn != 0) then continue
                          match cMap.getOpt ⟨b, kd, be - Int.ofNat bp, be - Int.ofNat bn⟩ with
                          | some cv =>
                            let wv := cv - mPen
                            if bp == 0 && bn == 0 then m00 := wv
                            else if bp == 0 then m01 := wv
                            else if bn == 0 then m10 := wv
                            else m11 := wv
                          | none => pure ()
                    tbl := tbl.push #[#[m00, m01], #[m10, m11]]
                    sigEW := (((sigEW.push m00).push m01).push m10).push m11
                  edgeW := edgeW.push tbl
                if !fc6EdgeWNoUnderflow gCnt halfNeg edgeW then throw "fc6_underflow"
                let mut dpM : Array (Array Int) := #[]
                match fc6Memo.find? (fun (sg, _) => sg == sigEW) with
                | some (_, mat) => dpM := mat
                | none =>
                  let mat := evalK4Fc6OutMax gCnt c.e1 c.e2 halfNeg edgeW
                  fc6Memo := fc6Memo.push (sigEW, mat)
                  dpM := mat
                let baseW := svPi + fBase + gBonus - (2 * c.A + Int.ofNat gCnt * c.Bp + c.M2)
                for tau in tauBnd do
                  if !activeTau tau then continue
                  let some ti := getTauAllI tau | throw "fc6_ti"
                  let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekRoot) | throw "fc6_dss"
                  let tW := baseW + dssV - c.X.getD ti 0
                  let some q3b := getQB s1 tau sh.ga1 | throw "fc6_q3"
                  let some q1b := getQB s2 tau sh.gb2 | throw "fc6_q1"
                  for pLi in [0:nP] do
                    for pRi in [0:nP] do
                      let dvm := matGet dpM pLi pRi negInf
                      if halfNeg < dvm then
                        let w := tW + dvm
                        let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                        for pb in [0:nPB] do
                          if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "fc6"
                  st := { st with nFc6Taus := st.nFc6Taus + 1 }
              else
                let pats := expandNormPats sh.bsBase.size c.e1 c.e2 0
                for pat in pats do
                  let some fSum := sumFArrOO hMap p.ooCutSep 5 sh.fsBase sh.bsBase pat | throw "a3e2_f"
                  let some bSum := sumBPat cMap p.ooCutSep sh.bsBase pat | throw "a3e2_b"
                  let pLi := pairIdxOf pairs pat.pL; let pRi := pairIdxOf pairs pat.pR
                  let basePat := svPi + fSum + bSum + gBonus -
                    (2 * c.A + Int.ofNat gCnt * c.Bp + Int.ofNat pat.nc1 * c.M + Int.ofNat pat.nc2 * c.Me2 + c.M2)
                  for tau in tauBnd do
                    if !activeTau tau then continue
                    let some ti := getTauAllI tau | throw "a3e2_ti"
                    let some dssV := getF hMap (mkDSSFace p s1 s2 tau sh.ekRoot) | throw "a3e2_dss"
                    let w := basePat + dssV - c.X.getD ti 0
                    let some q3b := getQB s1 tau sh.ga1 | throw "a3e2_q3"
                    let some q1b := getQB s2 tau sh.gb2 | throw "a3e2_q1"
                    let q3 := q3b * nP + pLi; let q1 := q1b * nP + pRi
                    for pb in [0:nPB] do
                      if pi2.getD (pb * nQ + q3) 0 + w > pi0.getD (pb * nQ + q1) 0 then throw "a3e2"
                      st := { st with nEdges := st.nEdges + 1 }
    st := { st with nFc6Caps := fc6Memo.size }
  if !checkBudget c then throw "budget"
  pure st

@[noinline] def checkK4OnlineSlice (cache : K2VerifiedCache) (bun : K4RawBundle) (sl : K4RawSlice) (pot : K4PotSlice)
    (bFullOverride : Option Nat := none) : Option OnlineStats :=
  (checkK4OnlineSliceDiag cache bun sl pot bFullOverride).toOption

@[noinline] def checkK4OnlineBundleWithCacheDiag (cache : K2VerifiedCache) (bun : K4RawBundle) (pots : Array K4PotSlice) :
    Except String OnlineStats := do
  if bun.slices.size != pots.size then throw "slice_cnt"
  let mut tot : OnlineStats := {}
  for i in [0:bun.slices.size] do
    match checkK4OnlineSliceDiag cache bun bun.slices[i]! pots[i]! with
    | .error e => throw s!"s{i}:{e}"
    | .ok st =>
      tot := {
        nEdges := tot.nEdges + st.nEdges
        nPsiBlks := tot.nPsiBlks + st.nPsiBlks
        nPsiIneqs := tot.nPsiIneqs + st.nPsiIneqs
        nFc6Caps := tot.nFc6Caps + st.nFc6Caps
        nFc6Taus := tot.nFc6Taus + st.nFc6Taus
        nCoreRows := tot.nCoreRows + st.nCoreRows
      }
  pure tot

@[noinline] def checkK4OnlineShardDiag (rawBuns rawPots : Array (Array Int)) (hintArr : Array Int) :
    Except String (OnlineStats × K2VerifiedCache) := do
  if rawBuns.size != rawPots.size then throw "shard_cnt"
  let some hints := decodeK2HintTable hintArr | throw "dec_hints"
  let mut buns : Array K4RawBundle := Array.emptyWithCapacity rawBuns.size
  let mut potArrs : Array (Array K4PotSlice) := Array.emptyWithCapacity rawPots.size
  for i in [0:rawBuns.size] do
    let some b := decodeK4RawBundle rawBuns[i]! | throw s!"dec_bun[{i}]"
    let some ps := decodeK4Pot rawPots[i]! | throw s!"dec_pot[{i}]"
    buns := buns.push b
    potArrs := potArrs.push ps
  let cache ← verifyShardK2Hints buns hints
  let mut tot : OnlineStats := {}
  for i in [0:buns.size] do
    let st ← checkK4OnlineBundleWithCacheDiag cache buns[i]! potArrs[i]!
    tot := {
      nEdges := tot.nEdges + st.nEdges
      nPsiBlks := tot.nPsiBlks + st.nPsiBlks
      nPsiIneqs := tot.nPsiIneqs + st.nPsiIneqs
      nFc6Caps := tot.nFc6Caps + st.nFc6Caps
      nFc6Taus := tot.nFc6Taus + st.nFc6Taus
      nCoreRows := tot.nCoreRows + st.nCoreRows
    }
  pure (tot, cache)

@[inline] def checkK4OnlineSliceBool (cache : K2VerifiedCache) (bun : K4RawBundle)
    (sl : K4RawSlice) (pot : K4PotSlice) (bFullOverride : Option Nat := none) : Bool :=
  (checkK4OnlineSliceDiag cache bun sl pot bFullOverride).isOk

@[inline] def checkK4OnlineBundleBool (cache : K2VerifiedCache) (bun : K4RawBundle)
    (pots : Array K4PotSlice) : Bool :=
  bun.slices.size == pots.size &&
  allIdx bun.slices.size fun i =>
    checkK4OnlineSliceBool cache bun (bun.slices.getD i default) (pots.getD i default)

@[noinline] def checkK4OnlineShard (rawBuns rawPots : Array (Array Int))
    (hintArr : Array Int) : Bool :=
  if rawBuns.size != rawPots.size then false
  else
    match decodeK2HintTable hintArr, rawBuns.mapM decodeK4RawBundle, rawPots.mapM decodeK4Pot with
    | some hints, some buns, some potArrs =>
      match verifyShardK2Hints buns hints with
      | .error _ => false
      | .ok cache =>
        allIdx buns.size fun i =>
          checkK4OnlineBundleBool cache (buns.getD i default) (potArrs.getD i default)
    | _, _, _ => false

end Online

end VoronoiK4

/-! ## Section 4: `VoronoiK3` — Unified Fixed-Skeleton Cyclic DP, Partition-Tree, & `PhysLeaf` (`FixedSkeletonDP`) -/

namespace VoronoiK3

open IntStream
open VoronoiK2

/-! ### 4A. Inherit-Not-Zero Mother Tables & Column Deltas -/

def applySparseDeltaAux (seen : List Nat) (cur : Array Int) :
    List (Nat × Int) → Option (Array Int)
  | [] => some cur
  | (idx, dv) :: rest =>
    if cur.size ≤ idx || seen.contains idx then none
    else
      let cur' := cur.set! idx (cur.getD idx 0 + dv)
      applySparseDeltaAux (idx :: seen) cur' rest

def applySparseDelta (base : Array Int) (deltas : List (Nat × Int)) : Option (Array Int) :=
  applySparseDeltaAux [] base deltas

inductive PsiMode where
  | off
  | cutEp
  deriving DecidableEq, Inhabited

structure MotherPriceTable where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  p1 : Array Int
  p2 : Array Int
  psi : Array Int
  deriving Inhabited

structure PriceTableDiff where
  dL : Int
  dp : List (Nat × Int)
  dlx : List (Nat × Int)
  dle : List (Nat × Int)
  dp1 : List (Nat × Int)
  dp2 : List (Nat × Int)
  dpsi : List (Nat × Int)
  deriving Inhabited

structure PriceTable where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  p1 : Array Int
  p2 : Array Int
  psi : Array Int
  deriving Inhabited

def checkPsiModeShape (psiMode : PsiMode) (m : MotherPriceTable) (d : PriceTableDiff) : Bool :=
  match psiMode with
  | .off => m.psi.isEmpty && d.dpsi.isEmpty
  | .cutEp => m.psi.size == m.p1.size

def resolvePriceTable (psiMode : PsiMode) (m : MotherPriceTable) (d : PriceTableDiff) :
    Option PriceTable :=
  if m.lx.size != m.le.size || m.p1.size != m.p2.size then none
  else if !checkPsiModeShape psiMode m d then none
  else
    match applySparseDelta m.p d.dp,
          applySparseDelta m.lx d.dlx,
          applySparseDelta m.le d.dle,
          applySparseDelta m.p1 d.dp1,
          applySparseDelta m.p2 d.dp2,
          applySparseDelta m.psi d.dpsi with
    | some p', some lx', some le', some p1', some p2', some psi' =>
      some ⟨m.L + d.dL, p', lx', le', p1', p2', psi'⟩
    | _, _, _, _, _, _ => none

@[inline] def checkPhysSlotCap (nTarget nSlots : Nat) : Bool :=
  5 ≤ 7 * nTarget && nSlots ≤ 7 * nTarget - 5

def prefixSumsAux (acc : Int) : List Int → List Int
  | [] => []
  | dv :: rest =>
    let acc' := acc + dv
    acc' :: prefixSumsAux acc' rest

def decodeColDeltas (nSlots nWords : Nat) (colDeltas : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if colDeltas.size != nSlots || nWords == 0 then none
  else if !(allArray colDeltas fun c => c.size == nWords) then none
  else
    let cols : Array (Array Int) :=
      colDeltas.map fun c => (prefixSumsAux 0 c.toList).toArray
    some ((List.range nWords).toArray.map fun wi =>
      (List.range nSlots).toArray.map fun s => (cols.getD s #[]).getD wi 0)

/-! ### 4B. Multi-Table Pareto Frontier Pruning -/

def vecDom : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (b ≤ a) && vecDom as bs
  | _, _ => false

def vecAdd : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

def vecHasNeg (v : List Int) : Bool :=
  v.any fun z => decide (z < 0)

def vecMin : List Int → Option Int
  | [] => none
  | [a] => some a
  | a :: b :: rest =>
    match vecMin (b :: rest) with
    | none => some a
    | some m => some (min a m)

def paretoInsert (x : List Int) (acc : List (List Int)) : List (List Int) :=
  if acc.any (fun y => vecDom y x) then acc
  else x :: acc.filter (fun z => !vecDom x z)

def paretoPrune (S : List (List Int)) : List (List Int) :=
  S.foldl (fun acc x => paretoInsert x acc) []

/-! ### 4C. Unified Fixed-Skeleton Cyclic DP (cyclic-skeleton + `k = 3` Engine `0` / `3`) -/

structure PsiPhase where
  used : Bool
  prox : Nat
  deriving Inhabited

structure PsiMove where
  isCut : Bool
  wi : Int
  wj : Int
  next : PsiPhase
  deriving Inhabited

def edgeMoves6 (ps : PsiPhase) : List PsiMove :=
  match ps.used, ps.prox with
  | false, 0 => [⟨false, 0, 0, ⟨false, 0⟩⟩, ⟨false, 0, -1, ⟨false, 1⟩⟩]
  | false, 1 => [⟨true, 1, 1, ⟨true, 2⟩⟩]
  | false, 2 => [⟨false, -1, 0, ⟨false, 0⟩⟩]
  | true, 0  => [⟨false, 0, 0, ⟨true, 0⟩⟩, ⟨false, 0, -1, ⟨true, 1⟩⟩]
  | true, 1  => []
  | true, 2  => [⟨false, -1, 0, ⟨true, 0⟩⟩]
  | _, _     => []

def edgeMoves2 (ps : PsiPhase) : List PsiMove :=
  match ps.used, ps.prox with
  | false, 0 => [⟨false, 0, 0, ⟨false, 0⟩⟩, ⟨true, 0, 0, ⟨true, 0⟩⟩]
  | true, 0  => [⟨false, 0, 0, ⟨true, 0⟩⟩]
  | _, _     => []

def proxCharge : Nat → Int
  | 0 => 0
  | 1 => -1
  | 2 => 1
  | _ => 0

inductive Schema301Mode where
  | oPort
  | pos
  deriving DecidableEq, Inhabited

inductive RegimeKind where
  | all
  | bh
  | z
  deriving DecidableEq, Inhabited

inductive DPSchemaMode where
  | schema301 (mode : Schema301Mode) (cSS : Nat) (c2Flag e1Flag : Bool)
      (psiMode : PsiMode) (noOrd00 : Bool) (gBounds : List (Nat × Nat × Nat))
  | k3Engine0 (regime : RegimeKind) (d : Nat)
  | k3Engine3 (regime : RegimeKind) (d : Nat)
  deriving Inhabited

def validateGBoundsAux (K gLo gMaxCore gMaxTip : Nat) (earTips : List Nat) (seen : List Nat) :
    List (Nat × Nat × Nat) → Bool
  | [] => true
  | (idx, lo, hi) :: rest =>
    let isTip := earTips.contains idx
    let domLo := if isTip then max 1 gLo else gLo
    let domHi := if isTip then gMaxTip else gMaxCore
    idx < K && !seen.contains idx && domLo ≤ lo && lo ≤ hi && hi ≤ domHi &&
      validateGBoundsAux K gLo gMaxCore gMaxTip earTips (idx :: seen) rest

def validateGBounds (K gLo gMaxCore gMaxTip : Nat) (earTips : List Nat)
    (gBounds : List (Nat × Nat × Nat)) : Bool :=
  validateGBoundsAux K gLo gMaxCore gMaxTip earTips [] gBounds

def matchBitsAt (p g : Nat) : List (List Nat) → Nat
  | [] => 0
  | w :: rest =>
    let tail := matchBitsAt p g rest
    let bit := if p < w.length && w.getD p (g + 1) == g then 1 else 0
    bit + 2 * tail

structure DPFilterSpec where
  K : Nat
  B0 : Nat
  gLo : Nat
  gHi : Nat
  gMaxTip : Nat
  c2Flag : Bool
  e1Flag : Bool
  psiMode : PsiMode
  posLo : Array Nat
  posHi : Array Nat
  isOrd : Array Bool
  earFu : List Nat
  earFm : List Nat
  reqHasZero : Option Bool
  reqDegS5 : Option Bool
  reqNonportZ : Option Bool
  reqMaxG2 : Option Bool
  reqNoOrd00 : Option Bool
  reqNoOrd000 : Option Bool
  exclWords : List (List Nat)
  deriving Inhabited

structure DPState where
  localState : Nat
  bSum : Nat
  e1Used : Bool
  e1Prox : Nat
  capUsed : Bool
  earCarryG : Nat
  hasZero : Bool
  hasDegS5 : Bool
  hasNonportZ : Bool
  hasGGe3 : Bool
  ordRun : Nat
  leadOrdRun : Nat
  allOrdZero : Bool
  hasOrd00 : Bool
  hasOrd000 : Bool
  exclMask : Nat
  deriving DecidableEq, Inhabited

structure TableTermSpec where
  faceIdxs : Array Nat
  bndIdxs : Array Nat
  piAngleNum : Int
  deriving Inhabited

structure DPTransEdge where
  srcLocal : Nat
  dstLocal : Nat
  gCur : Nat
  gNext : Nat
  srcE1Used : Bool
  srcE1Prox : Nat
  dstE1Used : Bool
  dstE1Prox : Nat
  isCutStep : Bool
  isCapStep : Bool
  capBAdd : Nat
  earCarryG : Nat
  tableTerms : Array TableTermSpec
  deriving Inhabited

structure FixedSkeletonDPCert where
  schemaMode : DPSchemaMode
  nTarget : Nat
  BFull : Nat
  K : Nat
  d : Nat
  den : Int
  kTables : Nat
  filter : DPFilterSpec
  startStates : Array (Nat × Nat)
  motherTables : Array MotherPriceTable
  tableDiffs : Array (Nat × PriceTableDiff)
  faceBounds : Array Int
  bndBounds : Array Int
  fixedTerms : Array TableTermSpec
  stepEdges : Array (Array DPTransEdge)
  deriving Inhabited

def evalTableTerm (den : Int) (faceBounds bndBounds : Array Int)
    (ts : TableTermSpec) : Option Int :=
  match sumBoundIdxsArr faceBounds ts.faceIdxs,
        sumBoundIdxsArr bndBounds ts.bndIdxs with
  | some fSum, some bSum =>
    let ang := if ts.piAngleNum == 0 then 0 else upperPiRat ts.piAngleNum den
    some (fSum + bSum + ang)
  | _, _ => none

def evalTableTermsVec (den : Int) (kTables : Nat) (faceBounds bndBounds : Array Int)
    (terms : List TableTermSpec) : Option (List Int) :=
  if terms.length != kTables then none
  else
    let rec go : List TableTermSpec → Option (List Int)
      | [] => some []
      | ts :: rest =>
        match evalTableTerm den faceBounds bndBounds ts, go rest with
        | some v, some vs => some (v :: vs)
        | _, _ => none
    go terms

def checkDPSchemaMode (cert : FixedSkeletonDPCert) : Bool :=
  0 < cert.den &&
  1 ≤ cert.kTables && cert.kTables ≤ 3 &&
  3 ≤ cert.K &&
  cert.filter.K == cert.K &&
  cert.filter.posLo.size == cert.K &&
  cert.filter.posHi.size == cert.K &&
  cert.filter.isOrd.size == cert.K &&
  cert.stepEdges.size == cert.K &&
  cert.fixedTerms.size == cert.kTables &&
  (match cert.schemaMode with
   | .schema301 mode cSS c2Flag e1Flag psiMode noOrd00 gBounds =>
     cert.d == 3 &&
     cert.nTarget == cert.BFull + cert.K + cert.d + (if c2Flag then 2 else 0) &&
     cert.kTables == 1 &&
     cSS ≤ 2 &&
     (!c2Flag || (mode == .pos && cSS == 0 && !e1Flag && psiMode == .off &&
       !noOrd00 && gBounds.isEmpty)) &&
     (!e1Flag || (!c2Flag && cSS ≤ 1)) &&
     (e1Flag || psiMode == .off) &&
     (!noOrd00 || (cSS == 0 && !c2Flag)) &&
     cert.filter.c2Flag == c2Flag &&
     cert.filter.e1Flag == e1Flag &&
     cert.filter.psiMode == psiMode &&
     cert.filter.B0 + (if e1Flag then 1 else 0) == cert.BFull &&
     validateGBounds cert.K cert.filter.gLo cert.filter.gHi cert.filter.gMaxTip
       cert.filter.earFm gBounds
   | .k3Engine0 _regime d =>
     2 ≤ d && d ≤ 5 && cert.d == d &&
     cert.nTarget == cert.BFull + cert.K + cert.d &&
     !cert.filter.c2Flag && !cert.filter.e1Flag &&
     cert.filter.psiMode == .off && cert.filter.B0 == cert.BFull
   | .k3Engine3 _regime d =>
     3 ≤ d && d ≤ 4 && cert.d == d &&
     cert.nTarget == cert.BFull + cert.K + cert.d &&
     !cert.filter.c2Flag && !cert.filter.e1Flag &&
     cert.filter.psiMode == .off && cert.filter.B0 == cert.BFull)

def checkMotherTableDiffs (cert : FixedSkeletonDPCert) : Bool :=
  allArray cert.tableDiffs fun (mid, diff) =>
    mid < cert.motherTables.size &&
    match resolvePriceTable cert.filter.psiMode
        (cert.motherTables.getD mid ⟨0, #[], #[], #[], #[], #[], #[]⟩) diff with
    | some _ => true
    | none => false

def validE1Step (e1Flag : Bool) (psiMode : PsiMode) (tr : DPTransEdge) : Bool :=
  if !e1Flag then
    !tr.srcE1Used && !tr.dstE1Used && tr.srcE1Prox == 0 && tr.dstE1Prox == 0 && !tr.isCutStep
  else match psiMode with
  | .off =>
    tr.srcE1Prox == 0 && tr.dstE1Prox == 0 &&
    ((!tr.srcE1Used && !tr.isCutStep && !tr.dstE1Used) ||
     (!tr.srcE1Used && tr.isCutStep && tr.dstE1Used) ||
     (tr.srcE1Used && !tr.isCutStep && tr.dstE1Used))
  | .cutEp =>
    tr.srcE1Prox < 3 && tr.dstE1Prox < 3 &&
    ((!tr.srcE1Used && !tr.isCutStep && !tr.dstE1Used) ||
     (!tr.srcE1Used && tr.isCutStep && tr.dstE1Used) ||
     (tr.srcE1Used && !tr.isCutStep && tr.dstE1Used))

def initDPState (spec : DPFilterSpec) (s0Local g0 e1Prox0 : Nat) : Option DPState :=
  let lo0 := spec.posLo.getD 0 spec.gLo
  let hi0 := spec.posHi.getD 0 spec.gHi
  let o0 := spec.isOrd.getD 0 false
  if g0 < lo0 || hi0 < g0 || spec.B0 < g0 then none
  else if g0 == 0 && spec.reqNonportZ == some false && o0 then none
  else
    let trackHz := spec.reqHasZero.isSome
    let trackD5 := spec.reqDegS5.isSome
    let trackNpz := spec.reqNonportZ.isSome
    let trackHg3 := spec.reqMaxG2.isSome
    let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
    let trackEx := !spec.exclWords.isEmpty
    let ord0 : Nat := if trackOrd && g0 == 0 && o0 then 1 else 0
    let fullMask : Nat := (1 <<< spec.exclWords.length) - 1
    let m0 : Nat := if trackEx then fullMask &&& matchBitsAt 0 g0 spec.exclWords else 0
    some {
      localState := s0Local
      bSum := g0
      e1Used := false
      e1Prox := e1Prox0
      capUsed := false
      earCarryG := if spec.earFu.contains 0 then g0 else 0
      hasZero := trackHz && (g0 == 0)
      hasDegS5 := trackD5 && o0 && (g0 == 1)
      hasNonportZ := trackNpz && o0 && (g0 == 0)
      hasGGe3 := trackHg3 && (3 ≤ g0)
      ordRun := ord0
      leadOrdRun := ord0
      allOrdZero := trackOrd && (g0 == 0 && o0)
      hasOrd00 := false
      hasOrd000 := false
      exclMask := m0
    }

def advanceDPState (spec : DPFilterSpec) (t : Nat) (st : DPState) (tr : DPTransEdge) :
    Option DPState :=
  if st.localState != tr.srcLocal || st.e1Used != tr.srcE1Used || st.e1Prox != tr.srcE1Prox then
    none
  else if !validE1Step spec.e1Flag spec.psiMode tr then none
  else if tr.isCapStep && (!spec.c2Flag || st.capUsed) then none
  else if !tr.isCapStep && tr.capBAdd != 0 then none
  else if tr.isCapStep && 2 * spec.gMaxTip < tr.capBAdd then none
  else if spec.earFm.contains t && tr.earCarryG != st.earCarryG then none
  else
    let pNxt := t + 1
    let gn := tr.gNext
    let loN := spec.posLo.getD pNxt spec.gLo
    let hiN := spec.posHi.getD pNxt spec.gHi
    let oi := spec.isOrd.getD pNxt false
    if gn < loN || hiN < gn then none
    else if gn == 0 && spec.reqNonportZ == some false && oi then none
    else
      let nCap := st.capUsed || tr.isCapStep
      let nbs := st.bSum + gn + tr.capBAdd
      let rem := spec.K - 2 - t
      let capRem := if spec.c2Flag && !nCap then 2 * spec.gMaxTip else 0
      if spec.B0 < nbs + rem * spec.gLo || nbs + rem * spec.gHi + capRem < spec.B0 then none
      else
        let trackHz := spec.reqHasZero.isSome
        let trackD5 := spec.reqDegS5.isSome
        let trackNpz := spec.reqNonportZ.isSome
        let trackHg3 := spec.reqMaxG2.isSome
        let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
        let trackEx := !spec.exclWords.isEmpty
        let (nor, nlor, noall, nh00, nh000) :=
          if !trackOrd then (0, 0, false, false, false)
          else if gn == 0 && oi then
            let nor' := min (st.ordRun + 1) 3
            (nor',
             if st.allOrdZero then nor' else st.leadOrdRun,
             st.allOrdZero,
             st.hasOrd00 || (2 ≤ nor'),
             st.hasOrd000 || (3 ≤ nor'))
          else
            (0, st.leadOrdRun, false, st.hasOrd00, st.hasOrd000)
        if trackOrd && spec.reqNoOrd00 == some true && 2 ≤ nor then none
        else if trackOrd && spec.reqNoOrd000 == some true && 3 ≤ nor then none
        else
          let nmm := if trackEx then st.exclMask &&& matchBitsAt pNxt gn spec.exclWords else 0
          some {
            localState := tr.dstLocal
            bSum := nbs
            e1Used := tr.dstE1Used
            e1Prox := tr.dstE1Prox
            capUsed := nCap
            earCarryG := if spec.earFu.contains pNxt then gn else if spec.earFu.contains t then st.earCarryG else 0
            hasZero := trackHz && (st.hasZero || gn == 0)
            hasDegS5 := trackD5 && (st.hasDegS5 || (oi && gn == 1))
            hasNonportZ := trackNpz && (st.hasNonportZ || (oi && gn == 0))
            hasGGe3 := trackHg3 && (st.hasGGe3 || 3 ≤ gn)
            ordRun := nor
            leadOrdRun := nlor
            allOrdZero := noall
            hasOrd00 := nh00
            hasOrd000 := nh000
            exclMask := nmm
          }

def acceptFinalDPState (spec : DPFilterSpec) (s0Local g0 e1Prox0 : Nat)
    (st : DPState) (tr : DPTransEdge) : Bool :=
  let tLast := spec.K - 1
  st.localState == tr.srcLocal &&
  tr.dstLocal == s0Local &&
  tr.gNext == g0 &&
  st.e1Used == tr.srcE1Used &&
  st.e1Prox == tr.srcE1Prox &&
  validE1Step spec.e1Flag spec.psiMode tr &&
  tr.dstE1Used == spec.e1Flag &&
  tr.dstE1Prox == e1Prox0 &&
  (!tr.isCapStep || (spec.c2Flag && !st.capUsed)) &&
  (tr.isCapStep || tr.capBAdd == 0) &&
  (!tr.isCapStep || tr.capBAdd ≤ 2 * spec.gMaxTip) &&
  (st.capUsed || tr.isCapStep) == spec.c2Flag &&
  (!spec.earFm.contains tLast || tr.earCarryG == st.earCarryG) &&
  st.bSum + tr.capBAdd == spec.B0 &&
  (spec.exclWords.isEmpty || st.exclMask == 0) &&
  (match spec.reqHasZero with | none => true | some want => st.hasZero == want) &&
  (match spec.reqDegS5 with | none => true | some want => st.hasDegS5 == want) &&
  (match spec.reqNonportZ with | none => true | some want => st.hasNonportZ == want) &&
  (match spec.reqMaxG2 with | none => true | some want => (!st.hasGGe3) == want) &&
  (let trackOrd := spec.reqNoOrd00.isSome || spec.reqNoOrd000.isSome
   if !trackOrd then true
   else
     let fh00 := if st.allOrdZero then 2 ≤ spec.K else (st.hasOrd00 || 2 ≤ st.ordRun + st.leadOrdRun)
     let fh000 := if st.allOrdZero then 3 ≤ spec.K else (st.hasOrd000 || 3 ≤ st.ordRun + st.leadOrdRun)
     (match spec.reqNoOrd00 with | none => true | some want => (!fh00) == want) &&
     (match spec.reqNoOrd000 with | none => true | some want => (!fh000) == want))

abbrev Frontier := List (List Int)
abbrev DPTable := List (DPState × Frontier)

def insertDP (q : DPState) (v : List Int) : DPTable → DPTable
  | [] => [(q, [v])]
  | (k, vs) :: rest =>
    if k == q then (k, v :: vs) :: rest
    else (k, vs) :: insertDP q v rest

def pruneDP (tbl : DPTable) : DPTable :=
  tbl.map fun (q, vs) => (q, paretoPrune vs)

def stepDPTable (spec : DPFilterSpec) (t : Nat)
    (wEdges : List (DPTransEdge × List Int)) (tbl : DPTable) : DPTable :=
  let raw := tbl.foldl (fun acc (st, vs) =>
    wEdges.foldl (fun acc2 (tr, wv) =>
      match advanceDPState spec t st tr with
      | none => acc2
      | some st' =>
        vs.foldl (fun acc3 v => insertDP st' (vecAdd v wv) acc3) acc2) acc) []
  pruneDP raw

def preweightStepEdges (cert : FixedSkeletonDPCert) (t : Nat) :
    Option (List (DPTransEdge × List Int)) :=
  let rec go : List DPTransEdge → Option (List (DPTransEdge × List Int))
    | [] => some []
    | tr :: rest =>
      match evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
              tr.tableTerms.toList,
            go rest with
      | some wv, some pairs => some ((tr, wv) :: pairs)
      | _, _ => none
  go (cert.stepEdges.getD t #[]).toList

def runDPIntermediate (cert : FixedSkeletonDPCert)
    (allWEdges : Array (List (DPTransEdge × List Int))) :
    Nat → DPTable → DPTable
  | 0, tbl => tbl
  | steps + 1, tbl =>
    let prev := runDPIntermediate cert allWEdges steps tbl
    stepDPTable cert.filter steps (allWEdges.getD steps []) prev

def preweightAllSteps (cert : FixedSkeletonDPCert) :
    Option (Array (List (DPTransEdge × List Int))) :=
  let rec go (t : Nat) : Option (List (List (DPTransEdge × List Int))) :=
    match t with
    | 0 => some []
    | t' + 1 =>
      match go t', preweightStepEdges cert t' with
      | some acc, some cur => some (acc ++ [cur])
      | _, _ => none
  (go cert.K).map List.toArray

def checkSingleStartDP (cert : FixedSkeletonDPCert) (fixedVec : List Int)
    (allWEdges : Array (List (DPTransEdge × List Int)))
    (s0Local g0 e1Prox0 : Nat) : Bool :=
  match initDPState cert.filter s0Local g0 e1Prox0 with
  | none => true
  | some st0 =>
    let tblLast := runDPIntermediate cert allWEdges (cert.K - 1) [(st0, [fixedVec])]
    let lastEdges := allWEdges.getD (cert.K - 1) []
    tblLast.all fun (st, vs) =>
      lastEdges.all fun (tr, wv) =>
        if acceptFinalDPState cert.filter s0Local g0 e1Prox0 st tr then
          vs.all fun v => vecHasNeg (vecAdd v wv)
        else true

/-- Exact bit-for-bit mirror of `FixedSkeletonDP.checkFixedSkeletonDP`. -/
@[noinline] def checkFixedSkeletonDP (cert : FixedSkeletonDPCert) : Bool :=
  checkDPSchemaMode cert &&
  checkMotherTableDiffs cert &&
  match evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
          cert.fixedTerms.toList,
        preweightAllSteps cert with
  | some fixedVec, some allWEdges =>
    let proxOpts : List Nat :=
      if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]
    allArray cert.startStates fun (s0Local, g0) =>
      proxOpts.all fun p0 =>
        checkSingleStartDP cert fixedVec allWEdges s0Local g0 p0
  | _, _ => false

/-! #### Bucketed `O(1)`-Lookup Accelerator for Large Fixed-Skeleton State Spaces -/

def dpBucketCount : Nat := 256

@[inline] def boolBit (b : Bool) : Nat := if b then 1 else 0

@[inline] def hashDPState (st : DPState) : Nat :=
  let h0 := st.localState * 131 + st.bSum * 17 + st.e1Prox * 7 + st.earCarryG * 29
  let h1 := h0 + st.ordRun * 53 + st.leadOrdRun * 19 + st.exclMask * 37
  let flags :=
    boolBit st.e1Used + 2 * boolBit st.capUsed + 4 * boolBit st.hasZero +
    8 * boolBit st.hasDegS5 + 16 * boolBit st.hasNonportZ + 32 * boolBit st.hasGGe3 +
    64 * boolBit st.allOrdZero + 128 * boolBit st.hasOrd00 + 256 * boolBit st.hasOrd000
  (h1 * 31 + flags) % dpBucketCount

abbrev BucketDPTable := Array DPTable

def emptyBucketDP : BucketDPTable := Array.replicate dpBucketCount []

def insertDPBucketed (bt : BucketDPTable) (q : DPState) (v : List Int) : BucketDPTable :=
  let b := hashDPState q
  let cur := bt.getD b []
  let bt' := bt.set! b []
  bt'.set! b (insertDP q v cur)

def pruneDPBucketed (bt : BucketDPTable) : BucketDPTable :=
  bt.map pruneDP

def stepDPBucketedAux (spec : DPFilterSpec) (t : Nat)
    (wEdges : List (DPTransEdge × List Int)) (bt : BucketDPTable)
    (i : Nat) (acc : BucketDPTable) : BucketDPTable :=
  if h : i < bt.size then
    let acc' := bt[i].foldl (fun a (st, vs) =>
      wEdges.foldl (fun a2 (tr, wv) =>
        match advanceDPState spec t st tr with
        | none => a2
        | some st' =>
          vs.foldl (fun a3 v => insertDPBucketed a3 st' (vecAdd v wv)) a2) a) acc
    stepDPBucketedAux spec t wEdges bt (i + 1) acc'
  else acc
termination_by bt.size - i

def stepDPBucketed (spec : DPFilterSpec) (t : Nat)
    (wEdges : List (DPTransEdge × List Int)) (bt : BucketDPTable) : BucketDPTable :=
  pruneDPBucketed (stepDPBucketedAux spec t wEdges bt 0 emptyBucketDP)

def runDPIntermediateBucketed (cert : FixedSkeletonDPCert)
    (allWEdges : Array (List (DPTransEdge × List Int))) :
    Nat → BucketDPTable → BucketDPTable
  | 0, bt => bt
  | steps + 1, bt =>
    let prev := runDPIntermediateBucketed cert allWEdges steps bt
    stepDPBucketed cert.filter steps (allWEdges.getD steps []) prev

def checkSingleStartDPBucketed (cert : FixedSkeletonDPCert) (fixedVec : List Int)
    (allWEdges : Array (List (DPTransEdge × List Int)))
    (s0Local g0 e1Prox0 : Nat) : Bool :=
  match initDPState cert.filter s0Local g0 e1Prox0 with
  | none => true
  | some st0 =>
    let initBt := insertDPBucketed emptyBucketDP st0 fixedVec
    let btLast := runDPIntermediateBucketed cert allWEdges (cert.K - 1) initBt
    let lastEdges := allWEdges.getD (cert.K - 1) []
    allArray btLast fun bucket =>
      bucket.all fun (st, vs) =>
        lastEdges.all fun (tr, wv) =>
          if acceptFinalDPState cert.filter s0Local g0 e1Prox0 st tr then
            vs.all fun v => vecHasNeg (vecAdd v wv)
          else true

/-- Hash-bucketed (`256`-way) fixed-skeleton cyclic DP verifier; proves the exact
same Pareto upward-soundness invariant as `checkFixedSkeletonDP` with `O(1)` state lookup. -/
@[noinline] def checkFixedSkeletonDPBucketed (cert : FixedSkeletonDPCert) : Bool :=
  checkDPSchemaMode cert &&
  checkMotherTableDiffs cert &&
  match evalTableTermsVec cert.den cert.kTables cert.faceBounds cert.bndBounds
          cert.fixedTerms.toList,
        preweightAllSteps cert with
  | some fixedVec, some allWEdges =>
    let proxOpts : List Nat :=
      if cert.filter.e1Flag && cert.filter.psiMode == .cutEp then [0, 1, 2] else [0]
    allArray cert.startStates fun (s0Local, g0) =>
      proxOpts.all fun p0 =>
        checkSingleStartDPBucketed cert fixedVec allWEdges s0Local g0 p0
  | _, _ => false

/-! ### 4D. Binary Partition-Tree & Sound `NODE_EMPTY` Verifier -/

inductive WordPred where
  | hasZero
  | degS5
  | hasNonportZ
  | br1MaxG2
  | noOrd00
  | noOrd000
  | skInSet (sids : List Nat)
  | wordInSet (words : List (List Nat))
  | posGe (pos thr : Nat)
  deriving Inhabited

def evalWordPred (pred : WordPred) (hShell : Array Nat) (sid : Nat) (word : List Nat) : Bool :=
  let K := word.length
  match pred with
  | .hasZero => word.contains 0
  | .degS5 =>
    anyIdx K fun i => hShell.getD i 0 == 3 && word.getD i 0 == 1
  | .hasNonportZ =>
    anyIdx K fun i => hShell.getD i 0 == 3 && word.getD i 0 == 0
  | .br1MaxG2 =>
    word.all fun g => g ≤ 2
  | .noOrd00 =>
    if K == 0 then true
    else !anyIdx K fun i =>
      let j := (i + 1) % K
      word.getD i 1 == 0 && word.getD j 1 == 0 &&
        hShell.getD i 0 == 3 && hShell.getD j 0 == 3
  | .noOrd000 =>
    if K == 0 then true
    else !anyIdx K fun i =>
      let j := (i + 1) % K
      let k := (i + 2) % K
      word.getD i 1 == 0 && word.getD j 1 == 0 && word.getD k 1 == 0 &&
        hShell.getD i 0 == 3 && hShell.getD j 0 == 3 && hShell.getD k 0 == 3
  | .skInSet sids => sids.contains sid
  | .wordInSet words => words.contains word
  | .posGe pos thr => thr ≤ word.getD pos 0

inductive PartitionTree where
  | split (pred : WordPred) (childTrue : PartitionTree) (childFalse : PartitionTree)
  | leaf (leafId : Nat)
  | empty
  | cand
  | k5
  deriving Inhabited

structure SkelMeta where
  sid : Nat
  hShell : Array Nat
  earTips : List Nat
  deriving Inhabited

structure DomainSpec where
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  gMax : Nat
  regime : RegimeKind
  cSS : Nat
  sids : List Nat
  deriving Inhabited

def wordInBaseDomain (dom : DomainSpec) (sk : SkelMeta) (sid : Nat) (word : List Nat) : Bool :=
  dom.sids.contains sid &&
  sk.sid == sid &&
  sk.hShell.size == dom.K &&
  word.length == dom.K &&
  word.sum == dom.B &&
  word.all (fun g => g ≤ dom.gMax) &&
  sk.earTips.all (fun fm => 1 ≤ word.getD fm 0) &&
  (match dom.regime with
   | .all => true
   | .bh => !word.contains 0
   | .z => word.contains 0)

inductive LeafKind where
  | active (leafId : Nat)
  | empty
  | cand
  | k5
  deriving Inhabited

structure LeafObligation where
  kind : LeafKind
  sids : List Nat
  constraints : List (WordPred × Bool)
  k5ExclWords : List (List Nat)
  deriving Inhabited

def wordInObligation (dom : DomainSpec) (sk : SkelMeta) (sid : Nat) (word : List Nat)
    (ob : LeafObligation) : Bool :=
  wordInBaseDomain dom sk sid word &&
  ob.sids.contains sid &&
  ob.constraints.all fun (pred, want) => evalWordPred pred sk.hShell sid word == want

def checkStrictSortedIn (allowed : List Nat) : List Nat → Bool
  | [] => false
  | [x] => allowed.contains x
  | x :: y :: rest => allowed.contains x && x < y && checkStrictSortedIn allowed (y :: rest)

def lexLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if x == y then lexLt xs ys else false
  | _, _ => false

def checkValidWordList (K B gMax : Nat) : List (List Nat) → Bool
  | [] => false
  | [w] => w.length == K && w.sum == B && w.all (fun g => g ≤ gMax)
  | w1 :: w2 :: rest =>
    w1.length == K && w1.sum == B && w1.all (fun g => g ≤ gMax) &&
      lexLt w1 w2 && checkValidWordList K B gMax (w2 :: rest)

def checkPredValid (dom : DomainSpec) : WordPred → Bool
  | .hasZero | .degS5 | .hasNonportZ | .br1MaxG2 | .noOrd00 | .noOrd000 => true
  | .skInSet sids => checkStrictSortedIn dom.sids sids
  | .wordInSet words => checkValidWordList dom.K dom.B dom.gMax words
  | .posGe pos thr => pos < dom.K && 1 ≤ thr && thr ≤ dom.gMax

def exclCapNonK5 : Nat := 60
def exclCapK5 : Nat := 500

def checkExclCaps (excl k5Excl : List (List Nat)) : Bool :=
  let nonK5 := (excl.filter fun w => !k5Excl.contains w).length
  let hasK5 := excl.any fun w => k5Excl.contains w
  nonK5 ≤ exclCapNonK5 && excl.length ≤ (if hasK5 then exclCapK5 else exclCapNonK5)

def nextK5Excl (childT : PartitionTree) (ws k5Excl : List (List Nat)) : List (List Nat) :=
  match childT with
  | .k5 => ws ++ k5Excl
  | _ => k5Excl

def collectObligationsAux (dom : DomainSpec) (nLeaves : Nat)
    (sids : List Nat) (constraints : List (WordPred × Bool))
    (k5Excl : List (List Nat)) :
    PartitionTree → Option (List LeafObligation)
  | .empty =>
    some [⟨.empty, sids, constraints, k5Excl⟩]
  | .cand =>
    if constraints.any (fun (p, want) => match p with | .wordInSet _ => want | _ => false) then
      some [⟨.cand, sids, constraints, k5Excl⟩]
    else none
  | .k5 =>
    if constraints.any (fun (p, want) => match p with | .wordInSet _ => want | _ => false) then
      some [⟨.k5, sids, constraints, k5Excl⟩]
    else none
  | .leaf lid =>
    if lid < nLeaves then
      some [⟨.active lid, sids, constraints, k5Excl⟩]
    else none
  | .split pred childT childF =>
    if !checkPredValid dom pred then none
    else
      match pred with
      | .skInSet pset =>
        let sidsT := sids.filter fun s => pset.contains s
        let sidsF := sids.filter fun s => !pset.contains s
        match collectObligationsAux dom nLeaves sidsT constraints k5Excl childT,
              collectObligationsAux dom nLeaves sidsF constraints k5Excl childF with
        | some oT, some oF => some (oT ++ oF)
        | _, _ => none
      | .wordInSet ws =>
        let k5ExclF := nextK5Excl childT ws k5Excl
        match collectObligationsAux dom nLeaves sids (constraints ++ [(pred, true)]) k5Excl childT,
              collectObligationsAux dom nLeaves sids (constraints ++ [(pred, false)]) k5ExclF childF with
        | some oT, some oF => some (oT ++ oF)
        | _, _ => none
      | _ =>
        match collectObligationsAux dom nLeaves sids (constraints ++ [(pred, true)]) k5Excl childT,
              collectObligationsAux dom nLeaves sids (constraints ++ [(pred, false)]) k5Excl childF with
        | some oT, some oF => some (oT ++ oF)
        | _, _ => none

def checkLeafIdBijection (nLeaves : Nat) (obs : List LeafObligation) : Bool :=
  let activeIds := obs.filterMap fun ob =>
    match ob.kind with | .active lid => some lid | _ => none
  activeIds.length == nLeaves &&
  allIdx nLeaves fun lid => activeIds.contains lid

@[noinline] def validatePartitionTree (dom : DomainSpec) (nLeaves : Nat) (tree : PartitionTree) :
    Option (List LeafObligation) :=
  if dom.B < 3 || dom.K < 3 || dom.d < 2 || dom.B + dom.K + dom.d != dom.nTarget ||
     dom.gMax == 0 || dom.sids.isEmpty then none
  else
    match collectObligationsAux dom nLeaves dom.sids [] [] tree with
    | none => none
    | some obs =>
      if checkLeafIdBijection nLeaves obs then some obs else none

def regimeMinG : RegimeKind → Nat
  | .bh => 1
  | _ => 0

def tightenPosBounds (dom : DomainSpec) (sk : SkelMeta)
    (constraints : List (WordPred × Bool)) : Array Nat × Array Nat :=
  let gLo0 := regimeMinG dom.regime
  let lo0 := (List.range dom.K).toArray.map fun i =>
    if sk.earTips.contains i then max 1 gLo0 else gLo0
  let hi0 := (List.range dom.K).toArray.map fun _ => dom.gMax
  constraints.foldl (fun (lo, hi) (pred, want) =>
    match pred, want with
    | .hasZero, false => (lo.map (fun x => max x 1), hi)
    | .br1MaxG2, true => (lo, hi.map (fun x => min x 2))
    | .hasNonportZ, false =>
      ((List.range dom.K).toArray.map fun i =>
        if sk.hShell.getD i 0 == 3 then max (lo.getD i 0) 1 else lo.getD i 0, hi)
    | .posGe pos thr, true =>
      if pos < dom.K then (lo.set! pos (max (lo.getD pos 0) thr), hi) else (lo, hi)
    | .posGe pos thr, false =>
      if pos < dom.K then (lo, hi.set! pos (min (hi.getD pos dom.gMax) (thr - 1))) else (lo, hi)
    | _, _ => (lo, hi)) (lo0, hi0)

def existsWordInBox (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation)
    (lo hi : Array Nat) : Nat → Nat → List Nat → Bool
  | 0, remB, acc =>
    remB == 0 && wordInObligation dom sk sk.sid acc.reverse ob
  | k + 1, remB, acc =>
    let pos := dom.K - (k + 1)
    let l := lo.getD pos 0
    let h := min (hi.getD pos 0) remB
    if h < l then false
    else
      anyIdx (h - l + 1) fun d =>
        let g := l + d
        existsWordInBox dom sk ob lo hi k (remB - g) (g :: acc)

def isWordInSetTrue : WordPred × Bool → Bool
  | (.wordInSet _, true) => true
  | _ => false

def checkEmptySkel (dom : DomainSpec) (sk : SkelMeta) (ob : LeafObligation) : Bool :=
  let (lo, hi) := tightenPosBounds dom sk ob.constraints
  if anyIdx dom.K (fun i => hi.getD i 0 < lo.getD i 0) then true
  else if dom.B < lo.toList.sum || hi.toList.sum < dom.B then true
  else
    match ob.constraints.find? isWordInSetTrue with
    | some (.wordInSet ws, true) =>
      ws.all fun w => !wordInObligation dom sk sk.sid w ob
    | _ =>
      !existsWordInBox dom sk ob lo hi dom.K dom.B []

def checkEmptyObligation (dom : DomainSpec) (skels : Array SkelMeta) (ob : LeafObligation) : Bool :=
  ob.sids.all fun sid =>
    match skels.toList.find? (fun sk => sk.sid == sid) with
    | none => false
    | some sk => checkEmptySkel dom sk ob

@[noinline] def checkAllEmptyLeaves (dom : DomainSpec) (skels : Array SkelMeta)
    (obs : List LeafObligation) : Bool :=
  obs.all fun ob =>
    match ob.kind with
    | .empty => checkEmptyObligation dom skels ob
    | _ => true

/-! ### 4E. Direct Physical-Price Leaf Verifier (`LEAF_MODE_PHYS` + explicit word lists) -/

inductive PhysEncMode where
  | sparseDelta
  | colDelta
  deriving DecidableEq, Inhabited

structure PhysWordTri where
  sid : Nat
  word : List Nat
  nVerts : Nat
  B : Nat
  nEdges : Nat
  faces : Array (Array (Nat × Nat × Int))
  bndEdges : Array (Nat × Nat × Nat)
  faceBoundIdxs : Array Nat
  bndBoundIdxs : Array Nat
  deriving Inhabited

structure PhysLeafCert where
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  den : Int
  encMode : PhysEncMode
  basePhysVecs : Array (Array Int)
  sparseDeltas : Array (List (Nat × Int))
  colDeltas : Array (Array Int)
  words : Array PhysWordTri
  faceBounds : Array Int
  bndBounds : Array Int
  deriving Inhabited

def checkPhysEdgeBalance (tri : PhysWordTri) (lx le : Array Int) : Bool :=
  let initX : Array Int := Array.replicate tri.nEdges 0
  let initE : Array Int := Array.replicate tri.nEdges 0
  let (bx1, be1, ok1) := tri.faces.toList.foldl (fun (bx, be, ok) fc =>
    if !ok || fc.size != 3 then (bx, be, false)
    else
      fc.toList.foldl (fun (bx', be', ok') (w, ei, sgn) =>
        if !ok' || tri.nVerts ≤ w || tri.nEdges ≤ ei || (sgn != 1 && sgn != -1) then
          (bx', be', false)
        else
          let vx := sgn * lx.getD ei 0
          let ve := sgn * le.getD ei 0
          (bx'.set! ei (bx'.getD ei 0 + vx), be'.set! ei (be'.getD ei 0 + ve), true))
        (bx, be, ok)) (initX, initE, true)
  if !ok1 then false
  else
    let (bx2, be2, ok2) := tri.bndEdges.toList.foldl (fun (bx, be, ok) (oi, oj, ei) =>
      if !ok || tri.B ≤ oi || tri.B ≤ oj || tri.nEdges ≤ ei then (bx, be, false)
      else
        (bx.set! ei (bx.getD ei 0 - lx.getD ei 0),
         be.set! ei (be.getD ei 0 - le.getD ei 0), true)) (bx1, be1, true)
    ok2 && allArray bx2 (· == 0) && allArray be2 (· == 0)

def decodePhysVecs (cert : PhysLeafCert) : Option (Array (Array Int)) :=
  let nWords := cert.words.size
  let expectedLen := 7 * cert.nTarget - 5
  if nWords == 0 || !checkPhysSlotCap cert.nTarget expectedLen ||
     cert.basePhysVecs.size != nWords ||
     !(allArray cert.basePhysVecs fun bv => bv.size == expectedLen) then
    none
  else
    match cert.encMode with
    | .sparseDelta =>
      if cert.sparseDeltas.size != nWords then none
      else
        let rec go (i : Nat) : Option (List (Array Int)) :=
          match i with
          | 0 => some []
          | i' + 1 =>
            match go i',
                  applySparseDelta (cert.basePhysVecs.getD i' #[])
                    (cert.sparseDeltas.getD i' []) with
            | some acc, some pv => some (acc ++ [pv])
            | _, _ => none
        (go nWords).map List.toArray
    | .colDelta =>
      match decodeColDeltas expectedLen nWords cert.colDeltas with
      | none => none
      | some offsets =>
        some ((List.range nWords).toArray.map fun wi =>
          let bv := cert.basePhysVecs.getD wi #[]
          let ov := offsets.getD wi #[]
          (List.range expectedLen).toArray.map fun s => bv.getD s 0 + ov.getD s 0)

def sumIntSliceAux (arr : Array Int) (base len i : Nat) (acc : Int) : Int :=
  if i < len then
    sumIntSliceAux arr base len (i + 1) (acc + arr.getD (base + i) 0)
  else acc
termination_by len - i

def checkPhysWord (cert : PhysLeafCert) (tri : PhysWordTri) (pvec : Array Int) : Bool :=
  let N := cert.nTarget
  let Bt := cert.B
  let E := 3 * N - Bt - 3
  let expectedLen := 7 * N - 5
  tri.nVerts == N &&
  tri.B == Bt &&
  tri.nEdges == E &&
  tri.word.length == cert.K &&
  tri.word.sum == Bt &&
  tri.faces.size == 2 * N - Bt - 2 &&
  tri.bndEdges.size == Bt &&
  tri.faceBoundIdxs.size == tri.faces.size &&
  tri.bndBoundIdxs.size == Bt &&
  pvec.size == expectedLen &&
  checkPhysSlotCap N pvec.size &&
  (let lInt := pvec.getD 0 0
   let intPSum := sumIntSliceAux pvec (1 + Bt) (N - Bt) 0 0
   let lx := (List.range E).toArray.map fun ei => pvec.getD (1 + N + ei) 0
   let le := (List.range E).toArray.map fun ei => pvec.getD (1 + N + E + ei) 0
   checkPhysEdgeBalance tri lx le &&
   match sumBoundIdxsArr cert.faceBounds tri.faceBoundIdxs,
         sumBoundIdxsArr cert.bndBounds tri.bndBoundIdxs with
   | some fSum, some bSum =>
     upperPiRat (-2 * (lInt + intPSum)) cert.den + fSum + bSum < 0
   | _, _ => false)

def noDupWordPairsAux (seen : List (Nat × List Nat)) : List PhysWordTri → Bool
  | [] => true
  | tri :: rest =>
    let key := (tri.sid, tri.word)
    !seen.contains key && noDupWordPairsAux (key :: seen) rest

@[noinline] def checkPhysLeaf (cert : PhysLeafCert) : Bool :=
  0 < cert.den &&
  3 ≤ cert.B && 3 ≤ cert.K && 2 ≤ cert.d &&
  cert.B + cert.K + cert.d == cert.nTarget &&
  noDupWordPairsAux [] cert.words.toList &&
  match decodePhysVecs cert with
  | none => false
  | some pvecs =>
    pvecs.size == cert.words.size &&
    allIdx cert.words.size fun wi =>
      checkPhysWord cert
        (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)
        (pvecs.getD wi #[])

/-! ### Decoded `Array Int` Parser for `PhysLeafCert` -/

def decodePhysWordTri (data : Array Int) (pos : Nat) : Option (PhysWordTri × Nat) := do
  let (sid, p) ← readNat data pos
  let (word, p) ← readList readNat data p
  let (nVerts, p) ← readNat data p
  let (B, p) ← readNat data p
  let (nEdges, p) ← readNat data p
  let (faces, p) ← readArray (readArray readNatNatInt) data p
  let (bndEdges, p) ← readArray readNatTriple data p
  let (faceBoundIdxs, p) ← readNatArray data p
  let (bndBoundIdxs, p) ← readNatArray data p
  some ({ sid, word, nVerts, B, nEdges, faces, bndEdges, faceBoundIdxs, bndBoundIdxs }, p)

def decodePhysLeafCert (data : Array Int) : Option PhysLeafCert := do
  let (nTarget, p) ← readNat data 0
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (den, p) ← readInt data p
  let (encTag, p) ← readNat data p
  let encMode ←
    if encTag == 0 then some PhysEncMode.sparseDelta
    else if encTag == 1 then some PhysEncMode.colDelta
    else none
  let (basePhysVecs, p) ← readArray readIntArray data p
  let (sparseDeltas, p) ← readArray (readList readNatIntPair) data p
  let (colDeltas, p) ← readArray readIntArray data p
  let (words, p) ← readArray decodePhysWordTri data p
  let (faceBounds, p) ← readIntArray data p
  let (bndBounds, p) ← readIntArray data p
  if p == data.size then
    some { nTarget, B, K, d, den, encMode, basePhysVecs, sparseDeltas, colDeltas, words, faceBounds, bndBounds }
  else none

/-- Direct decoded-`Array Int` checker for a `PhysLeaf` certificate. -/
@[noinline] def checkPhysLeafFromArray (data : Array Int) : Bool :=
  match decodePhysLeafCert data with
  | none => false
  | some cert => checkPhysLeaf cert

/-! ### Decoded `Array Int` Parser for `FixedSkeletonDPCert` -/

def decodePsiMode (data : Array Int) (pos : Nat) : Option (PsiMode × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.off, p)
  | some (1, p) | some (3, p) => some (.cutEp, p)
  | _ => none

def decodeSchema301Mode (data : Array Int) (pos : Nat) : Option (Schema301Mode × Nat) :=
  match readNat data pos with
  | some (1, p) | some (0, p) => some (.oPort, p)
  | some (3, p) => some (.pos, p)
  | _ => none

def decodeRegimeKind (data : Array Int) (pos : Nat) : Option (RegimeKind × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.all, p)
  | some (1, p) => some (.bh, p)
  | some (2, p) => some (.z, p)
  | _ => none

def decodeOptBool (data : Array Int) (pos : Nat) : Option (Option Bool × Nat) :=
  match readInt data pos with
  | some (-1, p) => some (none, p)
  | some (0, p) => some (some false, p)
  | some (1, p) => some (some true, p)
  | _ => none

def decodeDPSchemaMode (data : Array Int) (pos : Nat) : Option (DPSchemaMode × Nat) :=
  match readNat data pos with
  | some (0, p) => do
    let (mode, p) ← decodeSchema301Mode data p
    let (cSS, p) ← readNat data p
    let (c2Flag, p) ← readBool data p
    let (e1Flag, p) ← readBool data p
    let (psiMode, p) ← decodePsiMode data p
    let (noOrd00, p) ← readBool data p
    let (gBounds, p) ← readList readNatTriple data p
    some (.schema301 mode cSS c2Flag e1Flag psiMode noOrd00 gBounds, p)
  | some (1, p) => do
    let (regime, p) ← decodeRegimeKind data p
    let (d, p) ← readNat data p
    some (.k3Engine0 regime d, p)
  | some (2, p) => do
    let (regime, p) ← decodeRegimeKind data p
    let (d, p) ← readNat data p
    some (.k3Engine3 regime d, p)
  | _ => none

def decodeDPFilterSpec (data : Array Int) (pos : Nat) : Option (DPFilterSpec × Nat) := do
  let (K, p) ← readNat data pos
  let (B0, p) ← readNat data p
  let (gLo, p) ← readNat data p
  let (gHi, p) ← readNat data p
  let (gMaxTip, p) ← readNat data p
  let (c2Flag, p) ← readBool data p
  let (e1Flag, p) ← readBool data p
  let (psiMode, p) ← decodePsiMode data p
  let (posLo, p) ← readNatArray data p
  let (posHi, p) ← readNatArray data p
  let (isOrd, p) ← readArray readBool data p
  let (earFu, p) ← readList readNat data p
  let (earFm, p) ← readList readNat data p
  let (reqHasZero, p) ← decodeOptBool data p
  let (reqDegS5, p) ← decodeOptBool data p
  let (reqNonportZ, p) ← decodeOptBool data p
  let (reqMaxG2, p) ← decodeOptBool data p
  let (reqNoOrd00, p) ← decodeOptBool data p
  let (reqNoOrd000, p) ← decodeOptBool data p
  let (exclWords, p) ← readList (readList readNat) data p
  some ({
    K, B0, gLo, gHi, gMaxTip, c2Flag, e1Flag, psiMode, posLo, posHi, isOrd,
    earFu, earFm, reqHasZero, reqDegS5, reqNonportZ, reqMaxG2, reqNoOrd00,
    reqNoOrd000, exclWords
  }, p)

def decodeMotherPriceTable (data : Array Int) (pos : Nat) : Option (MotherPriceTable × Nat) := do
  let (L, p) ← readInt data pos
  let (pv, p) ← readIntArray data p
  let (lx, p) ← readIntArray data p
  let (le, p) ← readIntArray data p
  let (p1, p) ← readIntArray data p
  let (p2, p) ← readIntArray data p
  let (psi, p) ← readIntArray data p
  some ({ L, p := pv, lx, le, p1, p2, psi }, p)

def decodePriceTableDiff (data : Array Int) (pos : Nat) : Option (PriceTableDiff × Nat) := do
  let (dL, p) ← readInt data pos
  let (dp, p) ← readList readNatIntPair data p
  let (dlx, p) ← readList readNatIntPair data p
  let (dle, p) ← readList readNatIntPair data p
  let (dp1, p) ← readList readNatIntPair data p
  let (dp2, p) ← readList readNatIntPair data p
  let (dpsi, p) ← readList readNatIntPair data p
  some ({ dL, dp, dlx, dle, dp1, dp2, dpsi }, p)

def decodeTableDiffEntry (data : Array Int) (pos : Nat) : Option ((Nat × PriceTableDiff) × Nat) := do
  let (mid, p) ← readNat data pos
  let (diff, p) ← decodePriceTableDiff data p
  some ((mid, diff), p)

def decodeTableTermSpec (data : Array Int) (pos : Nat) : Option (TableTermSpec × Nat) := do
  let (faceIdxs, p) ← readNatArray data pos
  let (bndIdxs, p) ← readNatArray data p
  let (piAngleNum, p) ← readInt data p
  some ({ faceIdxs, bndIdxs, piAngleNum }, p)

def decodeDPTransEdge (data : Array Int) (pos : Nat) : Option (DPTransEdge × Nat) := do
  let (srcLocal, p) ← readNat data pos
  let (dstLocal, p) ← readNat data p
  let (gCur, p) ← readNat data p
  let (gNext, p) ← readNat data p
  let (srcE1Used, p) ← readBool data p
  let (srcE1Prox, p) ← readNat data p
  let (dstE1Used, p) ← readBool data p
  let (dstE1Prox, p) ← readNat data p
  let (isCutStep, p) ← readBool data p
  let (isCapStep, p) ← readBool data p
  let (capBAdd, p) ← readNat data p
  let (earCarryG, p) ← readNat data p
  let (tableTerms, p) ← readArray decodeTableTermSpec data p
  some ({
    srcLocal, dstLocal, gCur, gNext, srcE1Used, srcE1Prox, dstE1Used, dstE1Prox,
    isCutStep, isCapStep, capBAdd, earCarryG, tableTerms
  }, p)

def decodeFixedSkeletonDPCert (data : Array Int) : Option FixedSkeletonDPCert := do
  let (schemaMode, p) ← decodeDPSchemaMode data 0
  let (nTarget, p) ← readNat data p
  let (BFull, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (den, p) ← readInt data p
  let (kTables, p) ← readNat data p
  let (filter, p) ← decodeDPFilterSpec data p
  let (startStates, p) ← readArray readNatPair data p
  let (motherTables, p) ← readArray decodeMotherPriceTable data p
  let (tableDiffs, p) ← readArray decodeTableDiffEntry data p
  let (faceBounds, p) ← readIntArray data p
  let (bndBounds, p) ← readIntArray data p
  let (fixedTerms, p) ← readArray decodeTableTermSpec data p
  let (stepEdges, p) ← readArray (readArray decodeDPTransEdge) data p
  if p == data.size then
    some {
      schemaMode, nTarget, BFull, K, d, den, kTables, filter, startStates,
      motherTables, tableDiffs, faceBounds, bndBounds, fixedTerms, stepEdges
    }
  else none

/-- Direct decoded-`Array Int` checker for a fixed-skeleton cyclic DP certificate. -/
@[noinline] def checkFixedSkeletonDPFromArray (data : Array Int) : Bool :=
  match decodeFixedSkeletonDPCert data with
  | none => false
  | some cert => checkFixedSkeletonDP cert

/-- Hash-bucketed decoded-`Array Int` checker for large fixed-skeleton cyclic DP certificates. -/
@[noinline] def checkFixedSkeletonDPBucketedFromArray (data : Array Int) : Bool :=
  match decodeFixedSkeletonDPCert data with
  | none => false
  | some cert => checkFixedSkeletonDPBucketed cert

/-! ### Unified `K3-Tree` `sp4` Leaf Payload Decoder (`tag = 0` skip, `tag = 1` 5-table record) -/

/-- Decoded sub-record inside a unified `K3-Tree` `sp4` leaf. -/
inductive K3Sub where
  | inherit (subId : Int)
  | table (subId margin : Int) (cols : Array (Array (Int × Int)))
  deriving Inhabited

/-- Decoded leaf entry inside a unified `K3-Tree` `sp4` payload. -/
structure K3Leaf where
  leafIdx : Int
  leafId : Int
  subs : Array K3Sub
  deriving Inhabited

def decodeK3Sp4PairsAux (idxA valA : Array Int) :
    Nat → Nat → Nat → Int → Array (Int × Int) → Option (Array (Int × Int) × Nat × Nat)
  | 0, ip, vp, _, acc => some (acc, ip, vp)
  | rem + 1, ip, vp, cur, acc =>
    match readInt idxA ip, readInt valA vp with
    | some (di, ip'), some (v, vp') =>
      let cur' := cur + di
      decodeK3Sp4PairsAux idxA valA rem ip' vp' cur' (acc.push (cur', v))
    | _, _ => none

def decodeK3Sp4ColsAux (idxA valA : Array Int) :
    Nat → Nat → Nat → Array (Array (Int × Int)) →
    Option (Array (Array (Int × Int)) × Nat × Nat)
  | 0, ip, vp, acc => some (acc, ip, vp)
  | rem + 1, ip, vp, acc =>
    match readNat idxA ip with
    | none => none
    | some (n, ip1) =>
      if ip1 + n > idxA.size || vp + n > valA.size then none
      else
        match decodeK3Sp4PairsAux idxA valA n ip1 vp 0 (Array.emptyWithCapacity n) with
        | none => none
        | some (pairs, ip2, vp2) =>
          decodeK3Sp4ColsAux idxA valA rem ip2 vp2 (acc.push pairs)

def decodeK3Sp4SubsAux (metaA idxA valA : Array Int) :
    Nat → Nat → Nat → Nat → Array K3Sub →
    Option (Array K3Sub × Nat × Nat × Nat)
  | 0, mp, ip, vp, acc => some (acc, mp, ip, vp)
  | rem + 1, mp, ip, vp, acc =>
    match readInt metaA mp with
    | none => none
    | some (tag, mp1) =>
      if tag == 0 then
        match readInt metaA mp1 with
        | none => none
        | some (sid, mp2) =>
          decodeK3Sp4SubsAux metaA idxA valA rem mp2 ip vp (acc.push (.inherit sid))
      else if tag == 1 then
        match readInt metaA mp1, readInt metaA (mp1 + 1) with
        | some (sid, _), some (mgn, mp2) =>
          match decodeK3Sp4ColsAux idxA valA 5 ip vp (Array.emptyWithCapacity 5) with
          | none => none
          | some (cols, ip2, vp2) =>
            decodeK3Sp4SubsAux metaA idxA valA rem mp2 ip2 vp2 (acc.push (.table sid mgn cols))
        | _, _ => none
      else none

def decodeK3Sp4LeavesAux (metaA idxA valA : Array Int) (fuel : Nat)
    (mp ip vp : Nat) (acc : Array K3Leaf) : Option (Array K3Leaf) :=
  if mp == metaA.size then
    if ip == idxA.size && vp == valA.size then some acc else none
  else match fuel with
  | 0 => none
  | fuel' + 1 =>
    match readInt metaA mp, readInt metaA (mp + 1), readNat metaA (mp + 2) with
    | some (li, _), some (lid, _), some (ns, mp1) =>
      match decodeK3Sp4SubsAux metaA idxA valA ns mp1 ip vp (Array.emptyWithCapacity ns) with
      | none => none
      | some (subs, mp2, ip2, vp2) =>
        decodeK3Sp4LeavesAux metaA idxA valA fuel' mp2 ip2 vp2 (acc.push ⟨li, lid, subs⟩)
    | _, _, _ => none

/-- Decode unified `K3-Tree` `sp4` payload (`tag = 0` skip and `tag = 1` 5-table record). -/
@[noinline] def decodeK3Sp4 (metaA idxA valA : Array Int) : Option (Array K3Leaf) :=
  decodeK3Sp4LeavesAux metaA idxA valA metaA.size 0 0 0 #[]


/-! ### Typed `Array Int` Partition-Tree Bundle Decoder & Checker -/

def decodeWordPred (data : Array Int) (pos : Nat) : Option (WordPred × Nat) := do
  let (tag, p) ← readNat data pos
  match tag with
  | 0 => some (.hasZero, p)
  | 1 => some (.degS5, p)
  | 2 => some (.hasNonportZ, p)
  | 3 => some (.br1MaxG2, p)
  | 4 => some (.noOrd00, p)
  | 5 => some (.noOrd000, p)
  | 6 =>
    let (sids, p1) ← readList readNat data p
    some (.skInSet sids, p1)
  | 7 =>
    let (words, p1) ← readList (readList readNat) data p
    some (.wordInSet words, p1)
  | 8 =>
    let (posV, p1) ← readNat data p
    let (thr, p2) ← readNat data p1
    some (.posGe posV thr, p2)
  | _ => none

def decodePartitionTreeFuel (data : Array Int) : Nat → Nat → Option (PartitionTree × Nat)
  | 0, _ => none
  | fuel + 1, pos => do
    let (tag, p) ← readNat data pos
    match tag with
    | 0 =>
      let (pred, p1) ← decodeWordPred data p
      let (ct, p2) ← decodePartitionTreeFuel data fuel p1
      let (cf, p3) ← decodePartitionTreeFuel data fuel p2
      some (.split pred ct cf, p3)
    | 1 =>
      let (lid, p1) ← readNat data p
      some (.leaf lid, p1)
    | 2 => some (.empty, p)
    | 3 => some (.cand, p)
    | 4 => some (.k5, p)
    | _ => none

def decodeSkelMeta (data : Array Int) (pos : Nat) : Option (SkelMeta × Nat) := do
  let (sid, p) ← readNat data pos
  let (hShell, p) ← readNatArray data p
  let (earTips, p) ← readList readNat data p
  some ({ sid, hShell, earTips }, p)

def decodeDomainSpec (data : Array Int) (pos : Nat) : Option (DomainSpec × Nat) := do
  let (nTarget, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (gMax, p) ← readNat data p
  let (regime, p) ← decodeRegimeKind data p
  let (cSS, p) ← readNat data p
  let (sids, p) ← readList readNat data p
  some ({ nTarget, B, K, d, gMax, regime, cSS, sids }, p)

structure PartitionTreeBundle where
  dom : DomainSpec
  skels : Array SkelMeta
  nLeaves : Nat
  tree : PartitionTree
  deriving Inhabited

def decodePartitionTreeBundle (data : Array Int) : Option PartitionTreeBundle := do
  let (dom, p) ← decodeDomainSpec data 0
  let (skels, p) ← readArray decodeSkelMeta data p
  let (nLeaves, p) ← readNat data p
  let (tree, p) ← decodePartitionTreeFuel data (data.size + 1) p
  if p == data.size then some { dom, skels, nLeaves, tree } else none

@[noinline] def checkPartitionTreeBundleFromArray (data : Array Int) : Bool :=
  match decodePartitionTreeBundle data with
  | none => false
  | some b =>
    match validatePartitionTree b.dom b.nLeaves b.tree with
    | none => false
    | some obs => checkAllEmptyLeaves b.dom b.skels obs

/-- Typed pure-`Init` decoder & validator for compact `CyclicDP` streams. -/
def decodeK301MotherAux (data : Array Int) : Nat → Nat → Array (Array (Array Int)) → Option (Array (Array (Array Int)) × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc => do
    let (slots, p1) ← readArrayAux readIntArray data 6 pos (Array.emptyWithCapacity 6)
    decodeK301MotherAux data rem p1 (acc.push slots)

def checkK301SlotsAux (data : Array Int) (ms : Array (Array Int)) : Nat → Nat → Nat → Option Nat
  | 0, _, pos => some pos
  | rem + 1, s, pos => do
    let (dl, p1) ← readList readNatIntPair data pos
    match applySparseDelta (ms.getD s #[]) dl with
    | none => none
    | some _ => checkK301SlotsAux data ms rem (s + 1) p1

def checkK301ItemsAux (data : Array Int) (mothers : Array (Array (Array Int))) :
    Nat → Nat → Nat → Option (Nat × Nat)
  | 0, pos, okCnt => some (okCnt, pos)
  | rem + 1, pos, okCnt => do
    let (mid, p1) ← readNat data pos
    if mothers.size ≤ mid then none
    else
      let p2 ← checkK301SlotsAux data (mothers.getD mid #[]) 6 0 p1
      checkK301ItemsAux data mothers rem p2 (okCnt + 1)

@[noinline] def checkK301TypedStreamFromArray (data : Array Int) : Option (Nat × Nat) := do
  let (tag, p) ← readNat data 0
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (uNum, p) ← readInt data p
  let (uDen, p) ← readInt data p
  let (den, p) ← readInt data p
  let (psiMode, p) ← readNat data p
  if tag != 301 || B + K + d != nTarget || den ≤ 0 || uDen ≤ 0 || uNum ≤ 0 || 3 < psiMode then none
  else
    let (nM, p) ← readNat data p
    let (mothers, p) ← decodeK301MotherAux data nM p (Array.emptyWithCapacity nM)
    let (nI, p) ← readNat data p
    let (okI, p) ← checkK301ItemsAux data mothers nI p 0
    if p == data.size then some (nM, okI) else none


/-! ### Complete Online-K2 Cyclic DP Decoder, Graph Builder & `checkFixedSkeletonDPBucketed` Driver -/

open VoronoiK2

/-- Flat role-key matching exact canonical tuple sort order for cyclic DP:
    `0="Ct", 1="D", 2="O", 3="S", 4="Se", 5="St"`. -/
structure V301 where
  tag : Nat
  a : List Int
  deriving DecidableEq, Inhabited

def cmpIntList : List Int → List Int → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpIntList xs ys
    | o => o

def V301.cmp (u v : V301) : Ordering :=
  match compare u.tag v.tag with
  | .eq => cmpIntList u.a v.a
  | o => o

instance : Ord V301 := ⟨V301.cmp⟩

def hashV301 (h : UInt64) (v : V301) : UInt64 :=
  v.a.foldl hashInt64Mix (hashInt64Mix h (Int.ofNat v.tag))

instance : K2Key V301 where
  hashK v := hashV301 14695981039346656037 v
  beqK a b := a == b

/-- Edge role-key matching exact canonical tuple sort order for cyclic DP:
    `eTag: 0="BND", 1="BND_ADJ", 2="BND_CUT", 3="BND_FAR", 4="DIFF", 5="SAME", 6="SAME_P"`
    `ft:   0="BND", 1="DDD", 2="DSS", 3="SDD", 4="SOO", 5="SSO", 6="SSS"`. -/
structure E301 where
  tag : Nat
  wi : Int
  wj : Int
  ft0 : Nat
  ft1 : Nat
  vu : V301
  vv : V301
  deriving DecidableEq, Inhabited

def E301.cmp (x y : E301) : Ordering :=
  match compare x.tag y.tag with
  | .eq =>
    match x.tag with
    | 1 => -- BND_ADJ: (tag, wi, wj, ft0, vu, vv)
      match compare x.wi y.wi, compare x.wj y.wj, compare x.ft0 y.ft0, V301.cmp x.vu y.vu with
      | .eq, .eq, .eq, .eq => V301.cmp x.vv y.vv
      | .eq, .eq, .eq, o => o
      | .eq, .eq, o, _ => o
      | .eq, o, _, _ => o
      | o, _, _, _ => o
    | 4 => -- DIFF: (tag, ft0, ft1, (vu, vv))
      match compare x.ft0 y.ft0, compare x.ft1 y.ft1, V301.cmp x.vu y.vu with
      | .eq, .eq, .eq => V301.cmp x.vv y.vv
      | .eq, .eq, o => o
      | .eq, o, _ => o
      | o, _, _ => o
    | _ => -- BND, BND_CUT, BND_FAR, SAME, SAME_P: (tag, ft0, vu, vv)
      match compare x.ft0 y.ft0, V301.cmp x.vu y.vu with
      | .eq, .eq => V301.cmp x.vv y.vv
      | .eq, o => o
      | o, _ => o
  | o => o

instance : Ord E301 := ⟨E301.cmp⟩

instance : K2Key E301 where
  hashK e :=
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat e.tag)) e.wi) e.wj
    let h := hashInt64Mix (hashInt64Mix h (Int.ofNat e.ft0)) (Int.ofNat e.ft1)
    hashV301 (hashV301 h e.vu) e.vv
  beqK a b := a == b

def ftCodeOfExport (c : Nat) : Nat :=
  -- Export map: 0=DDD, 1=SDD, 2=DSS, 3=SSS, 4=SSO, 5=SOO
  -- Alpha map:  0=BND, 1=DDD, 2=DSS, 3=SDD, 4=SOO, 5=SSO, 6=SSS
  match c with
  | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 6 | 4 => 5 | 5 => 4 | _ => 0

def coarsenV301 (modeId ftS ftO : Nat) (v : V301) : V301 :=
  if ftS == 0 || ftO == 0 then v
  else if modeId == 0 || modeId == 3 then v
  else if (ftS == 2 || ftS == 3 || ftS == 6) && (ftO == 2 || ftO == 3 || ftO == 6) then
    if v.tag == 3 then
      match v.a with
      | g :: rest => ⟨3, min g 2 :: rest⟩
      | [] => v
    else if v.tag == 5 then
      match v.a with
      | g :: _ => ⟨5, [min g 2]⟩
      | [] => v
    else if v.tag == 0 then
      match v.a with
      | sd :: g :: _ => ⟨0, [sd, min g 2]⟩
      | _ => v
    else v
  else v

def d3EdgeTag (modeId psiMode ftS ftO : Nat) (vu vv : V301)
    (od : Int := 0) (isCut : Bool := false) (wi wj : Int := 0) : Option E301 × Int :=
  if ftO == 0 then
    if isCut then
      let (a, b) := if V301.cmp vu vv != .gt then (vu, vv) else (vv, vu)
      (some ⟨2, 0, 0, ftS, 0, a, b⟩, 1)
    else if psiMode == 3 && (wi != 0 || wj != 0) then
      (some ⟨1, wi, wj, ftS, 0, vu, vv⟩, 1)
    else if psiMode == 3 then
      (some ⟨3, 0, 0, ftS, 0, vu, vv⟩, 1)
    else
      let (a, b) := if V301.cmp vu vv != .gt then (vu, vv) else (vv, vu)
      (some ⟨0, 0, 0, ftS, 0, a, b⟩, 1)
  else
    let eu := coarsenV301 modeId ftS ftO vu
    let ev := coarsenV301 modeId ftS ftO vv
    let (ep0, ep1) := if V301.cmp eu ev != .gt then (eu, ev) else (ev, eu)
    if ftS != ftO then
      if ftS < ftO then (some ⟨4, 0, 0, ftS, ftO, ep0, ep1⟩, 1)
      else (some ⟨4, 0, 0, ftO, ftS, ep0, ep1⟩, -1)
    else if ftS == 2 && od != 0 then
      (some ⟨6, 0, 0, 2, 0, ep0, ep1⟩, od)
    else if eu == ev then
      (none, 0)
    else
      (some ⟨5, 0, 0, ftS, 0, ep0, ep1⟩, if V301.cmp eu ev == .lt then 1 else -1)

@[inline] def oWithCut301 (psiMode : Nat) (o : V301) (cv : Int) : V301 :=
  if psiMode == 3 then ⟨o.tag, o.a ++ [cv]⟩ else o

@[inline] def cutVOf301 (prox : Nat) : Int :=
  if prox == 1 || prox == 2 then 1 else 0

structure Skel301 where
  K : Nat
  Kp : Nat
  cSS : Nat
  d : Nat
  i2f : Array Nat
  isTip : Array Bool
  ears : Array (Nat × Nat)          -- (rep, fm)
  degD : Array Nat
  hShell : Array Nat
  portType : Array Nat
  shellAdjDeep : Array (Array Nat)
  dddEdgeNbrs : Array (Nat × Nat × Nat × Nat × Nat × Nat)  -- alpha ft codes
  sddEdgeNbrs : Array (Array (Nat × Nat × Nat × Nat × Nat)) -- alpha ft codes
  dssDeep : Array Nat
  dssLeftIsSdd : Array Bool
  dssRightIsSdd : Array Bool
  deriving Inhabited

structure K301FullMother where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  p1 : Array Int
  p2 : Array Int
  psi : Array Int
  deriving Inhabited

structure K301FullItem where
  skIdx : Nat
  mid : Nat
  dL : Int
  dp : List (Nat × Int)
  dlx : List (Nat × Int)
  dle : List (Nat × Int)
  dp1 : List (Nat × Int)
  dp2 : List (Nat × Int)
  dpsi : List (Nat × Int)
  deriving Inhabited

structure K301FullCert where
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  uNum : Int
  uDen : Int
  den : Int
  gmc : Nat
  gmt : Nat
  cSS : Nat
  c2Flag : Nat
  e1Flag : Nat
  psiMode : Nat
  modeId : Nat
  noOrd00 : Nat
  gBounds : List (Nat × Nat × Nat)
  skels : Array Skel301
  mothers : Array K301FullMother
  items : Array K301FullItem
  deriving Inhabited

def decodeSkel301 (data : Array Int) (pos : Nat) : Option (Skel301 × Nat) := do
  let (K, p) ← readNat data pos
  let (Kp, p) ← readNat data p
  let (cSS, p) ← readNat data p
  let (d, p) ← readNat data p
  let (i2f, p) ← readNatArray data p
  let (isTip, p) ← readArray readBool data p
  let (ears, p) ← readArray readNatPair data p
  let (degD, p) ← readNatArray data p
  let (hShell, p) ← readNatArray data p
  let (portType, p) ← readNatArray data p
  let (shellAdjDeep, p) ← readArray readNatArray data p
  let readDdd := fun (dt : Array Int) (q : Nat) => do
    let (d0, q) ← readNat dt q; let (d1, q) ← readNat dt q; let (d2, q) ← readNat dt q
    let (f12, q) ← readNat dt q; let (f20, q) ← readNat dt q; let (f01, q) ← readNat dt q
    some ((d0, d1, d2, ftCodeOfExport f12, ftCodeOfExport f20, ftCodeOfExport f01), q)
  let (dddEdgeNbrs, p) ← readArray readDdd data p
  let readSdd := fun (dt : Array Int) (q : Nat) => do
    let (du, q) ← readNat dt q; let (dv, q) ← readNat dt q
    let (fd, q) ← readNat dt q; let (fsv, q) ← readNat dt q; let (fsu, q) ← readNat dt q
    some ((du, dv, ftCodeOfExport fd, ftCodeOfExport fsv, ftCodeOfExport fsu), q)
  let (sddEdgeNbrs, p) ← readArray (readArray readSdd) data p
  let (dssDeep, p) ← readNatArray data p
  let (dssLeftIsSdd, p) ← readArray readBool data p
  let (dssRightIsSdd, p) ← readArray readBool data p
  some ({ K, Kp, cSS, d, i2f, isTip, ears, degD, hShell, portType, shellAdjDeep,
          dddEdgeNbrs, sddEdgeNbrs, dssDeep, dssLeftIsSdd, dssRightIsSdd }, p)

def decodeK301FullMother (data : Array Int) (pos : Nat) : Option (K301FullMother × Nat) := do
  let (L, p) ← readInt data pos
  let (pv, p) ← readIntArray data p
  let (lx, p) ← readIntArray data p
  let (le, p) ← readIntArray data p
  let (p1, p) ← readIntArray data p
  let (p2, p) ← readIntArray data p
  let (psi, p) ← readIntArray data p
  some ({ L, p := pv, lx, le, p1, p2, psi }, p)

def decodeK301FullItem (data : Array Int) (pos : Nat) : Option (K301FullItem × Nat) := do
  let (skIdx, p) ← readNat data pos
  let (mid, p) ← readNat data p
  let (dL, p) ← readInt data p
  let (dp, p) ← readList readNatIntPair data p
  let (dlx, p) ← readList readNatIntPair data p
  let (dle, p) ← readList readNatIntPair data p
  let (dp1, p) ← readList readNatIntPair data p
  let (dp2, p) ← readList readNatIntPair data p
  let (dpsi, p) ← readList readNatIntPair data p
  some ({ skIdx, mid, dL, dp, dlx, dle, dp1, dp2, dpsi }, p)

def decodeK301FullHdr (data : Array Int) : Option ((Nat × Nat × Nat × Nat × Nat × Int × Int × Int × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) × Nat) := do
  let (tag, p) ← readNat data 0
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (uNum, p) ← readInt data p
  let (uDen, p) ← readInt data p
  let (den, p) ← readInt data p
  let (gmc, p) ← readNat data p
  let (gmt, p) ← readNat data p
  let (cSS, p) ← readNat data p
  let (c2Flag, p) ← readNat data p
  let (e1Flag, p) ← readNat data p
  let (psiMode, p) ← readNat data p
  let (modeId, p) ← readNat data p
  let (noOrd00, p) ← readNat data p
  some ((tag, nTarget, B, K, d, uNum, uDen, den, gmc, gmt, cSS, c2Flag, e1Flag, psiMode, modeId, noOrd00), p)

def decodeK301FullCert (data : Array Int) : Option K301FullCert := do
  let ((tag, nTarget, B, K, d, uNum, uDen, den, gmc, gmt, cSS, c2Flag, e1Flag, psiMode, modeId, noOrd00), p) ← decodeK301FullHdr data
  if tag != 301 then none
  else
    let (gBounds, p) ← readList readNatTriple data p
    let (skels, p) ← readArray decodeSkel301 data p
    let (mothers, p) ← readArray decodeK301FullMother data p
    let (items, p) ← readArray decodeK301FullItem data p
    if p == data.size then
      some { nTarget, B, K, d, uNum, uDen, den, gmc, gmt, cSS, c2Flag, e1Flag,
             psiMode, modeId, noOrd00, gBounds, skels, mothers, items }
    else none

/-! #### Metadata, States, Psi Transitions & Sorted Deduplication -/

@[inline] def pump6_301 (phL phR : Nat) : Int :=
  if phL == 0 && phR == 0 then 0
  else if phL == 0 then 1
  else if phR == 0 then 2
  else if phL == 1 && phR == 2 then 3
  else if phL == 1 then 4
  else if phR == 2 then 5
  else 6

structure SkelMeta301 where
  K : Nat
  Kp : Nat
  ears : Array (Nat × Nat × Nat × Nat)  -- (rep, fu, fm, fv)
  earFu : List Nat
  earFm : List Nat
  earFv : List Nat
  dv : Array V301
  phFull : Array Nat
  pmpR : Array Int
  sDt : Array Int
  usePos : Bool
  usePortRef : Bool
  modeId : Nat
  ssoInnerFt : Array Nat
  dssOdR : Array Int
  dssOdL : Array Int
  dssAtFull : Array (Option Nat)
  pt : Array Nat
  deriving Inhabited

def mkSkelMeta301 (sk : Skel301) (modeId : Nat) : SkelMeta301 :=
  let K := sk.K
  let Kp := sk.Kp
  let ears := sk.ears.map fun (rep, fm) =>
    let fu := sk.i2f.getD rep 0
    let fv := sk.i2f.getD ((rep + 1) % Kp) 0
    (rep, fu, fm, fv)
  let earFu := ears.toList.map fun (_, fu, _, _) => fu
  let earFm := ears.toList.map fun (_, _, fm, _) => fm
  let earFv := ears.toList.map fun (_, _, _, fv) => fv
  let usePos := modeId == 3
  let usePortRef := modeId == 1
  let dv := Array.ofFn fun j : Fin sk.d =>
    if usePos then ⟨1, [Int.ofNat j.val]⟩
    else ⟨1, [Int.ofNat (max 4 (min (sk.degD.getD j.val 4) 9))]⟩
  let zpIn := Array.ofFn fun u : Fin Kp =>
    if sk.portType.getD (sk.i2f.getD u.val 0) 0 ≥ 1 then (1 : Int) else 0
  let isPFull : Array Bool := Array.ofFn fun i : Fin K =>
    decide (sk.portType.getD i.val 0 ≥ 1)
  let phFull := Array.ofFn fun i : Fin K =>
    if isPFull.getD i.val false || sk.isTip.getD i.val false then 0
    else
      let pl := isPFull.getD ((i.val + K - 1) % K) false
      let pr := isPFull.getD ((i.val + 1) % K) false
      if pl && pr then 3 else if pl then 1 else if pr then 2 else 4
  let pmpR := Array.ofFn fun i : Fin K =>
    pump6_301 (phFull.getD i.val 0) (phFull.getD ((i.val + 1) % K) 0)
  let sDt := Array.ofFn fun i : Fin K =>
    if !usePortRef || sk.isTip.getD i.val false then 0
    else
      let dn := (sk.shellAdjDeep.getD i.val #[]).toList.map (fun dj => sk.degD.getD dj 4)
      match dn with
      | [] => 0
      | d0 :: rest =>
        let mn := rest.foldl min d0
        let mx := rest.foldl max d0
        (if mn ≤ 5 then (1 : Int) else 0) + (if mx ≥ 7 then (2 : Int) else 0)
  let ssoInnerFt := Array.ofFn fun i : Fin K =>
    if earFu.contains i.val || earFm.contains i.val then 6 else 2 -- SSS=6, DSS=2
  let dssOdR := Array.ofFn fun u : Fin Kp =>
    if sk.dssRightIsSdd.getD u.val false then (0 : Int)
    else zpIn.getD u.val 0 - zpIn.getD ((u.val + 2) % Kp) 0
  let dssOdL := Array.ofFn fun u : Fin Kp =>
    if sk.dssLeftIsSdd.getD u.val false then (0 : Int)
    else zpIn.getD ((u.val + 1) % Kp) 0 - zpIn.getD ((u.val + Kp - 1) % Kp) 0
  let dssAtFull := (List.range Kp).foldl (fun (acc : Array (Option Nat)) u =>
    acc.set! (sk.i2f.getD u 0) (some u)) (Array.replicate K none)
  { K, Kp, ears, earFu, earFm, earFv, dv, phFull, pmpR, sDt, usePos, usePortRef,
    modeId, ssoInnerFt, dssOdR, dssOdL, dssAtFull, pt := sk.portType }

def SkelMeta301.sv (m : SkelMeta301) (i g : Nat) : V301 :=
  let g4 : Int := Int.ofNat (min g 4)
  if m.usePos then
    if m.earFm.contains i then ⟨5, [Int.ofNat i, g4]⟩ else ⟨3, [Int.ofNat i, g4]⟩
  else if m.earFm.contains i then ⟨5, [g4]⟩
  else
    let inU := m.earFu.contains i
    let inV := m.earFv.contains i
    let pc : Int := Int.ofNat (min (m.pt.getD i 0) 2)
    if inU || inV then
      let ke : Int := if inU && inV then 3 else if inU then 1 else 2
      if m.usePortRef then ⟨4, [ke, g4, pc, m.sDt.getD i 0]⟩ else ⟨4, [ke, g4, pc]⟩
    else if m.usePortRef then
      let p4 : Int := if m.phFull.getD i 0 == 4 then 1 else 0
      if pc == 0 then ⟨3, [g4, pc, p4, m.sDt.getD i 0]⟩ else ⟨3, [g4, pc, m.sDt.getD i 0]⟩
    else ⟨3, [g4, pc]⟩

def SkelMeta301.svCap (m : SkelMeta301) (side g diag : Nat) : V301 :=
  let g4 : Int := Int.ofNat (min g 4)
  if m.usePos then ⟨0, [Int.ofNat side, g4, Int.ofNat diag]⟩
  else ⟨0, [Int.ofNat side, g4]⟩

def SkelMeta301.oWide (m : SkelMeta301) (p3 n3 : Int) : V301 :=
  if m.modeId == 0 then ⟨2, [5]⟩ else ⟨2, [5, 2 * p3 + n3]⟩

def SkelMeta301.o4 (m : SkelMeta301) (i : Nat) (u v : Int) (isCap : Bool := false) (capPos : Int := 0) : V301 :=
  if m.usePos then
    if isCap then ⟨2, [4, -(if capPos != 0 then capPos else 1), u, v]⟩
    else ⟨2, [4, Int.ofNat i, u, v]⟩
  else if m.modeId == 0 then ⟨2, [4, 2 * u + v]⟩
  else ⟨2, [4, if isCap then 0 else m.pmpR.getD i 0, u, v]⟩

def SkelMeta301.o3 (m : SkelMeta301) (i : Nat) (p3 n3 : Int) (isCap : Bool := false) (capSide : Int := 0) : V301 :=
  if m.usePos then
    if isCap then ⟨2, [3, -(if capSide != 0 then capSide else 1), p3, n3]⟩
    else ⟨2, [3, Int.ofNat i, p3, n3]⟩
  else if m.modeId == 0 then ⟨2, [3, 2 * p3 + n3]⟩
  else
    let code : Int :=
      if p3 != 0 || n3 != 0 then
        if p3 != 0 && n3 != 0 then 4 else if n3 != 0 then 5 else 6
      else if isCap || m.phFull.getD i 0 == 0 then 0 else Int.ofNat (m.phFull.getD i 0)
    ⟨2, [3, code, if isCap then 0 else m.sDt.getD i 0]⟩

def d3States (modeId gMaxAll : Nat) : List (Nat × Nat) :=
  if modeId == 2 then
    [(1, 0), (1, 1)] ++ (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))
  else if modeId == 0 then
    [(0, 0), (1, 0), (1, 1), (1, 2)] ++ (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))
  else
    (List.range 4).map (fun c => (0, c)) ++
    (List.range 4).map (fun c => (1, c)) ++
    (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))

def d3NextStates (modeId gMaxAll : Nat) (sc : Nat × Nat) : List (Nat × Nat) :=
  let all := d3States modeId gMaxAll
  let (gi, ti) := sc
  if modeId == 2 then
    all.filter fun (gn, tn) => if gn == 1 then tn == (if gi == 1 then 0 else 1) else tn == 0
  else if modeId == 0 then
    [(0, 0), (1, if gi == 0 then 2 else if gi == 1 then 0 else 1)] ++
    (List.range (gMaxAll - 1)).map (fun k => (k + 2, 0))
  else
    if gi == 0 then
      let p3 := (ti >>> 1) &&& 1
      let n3 := ti &&& 1
      all.filter fun (gn, tn) =>
        (gn == 0 && tn == ti) || (gn == 1 && n3 == 0 && tn == 2 + p3) || (gn ≥ 2 && n3 == 1 && tn == 0)
    else
      let p3f := if gi ≥ 2 then 1 else 0
      all.filter fun (gn, tn) =>
        (gn == 0 && ((tn >>> 1) &&& 1) == p3f) || (gn == 1 && tn == p3f) || (gn ≥ 2 && tn == 0)

def psiMoves301 (psiMode : Nat) (used : Bool) (prox : Nat) : List (Bool × Int × Int × Bool × Nat) :=
  if psiMode == 0 then
    match used, prox with
    | false, 0 => [(false, 0, 0, false, 0), (true, 0, 0, true, 0)]
    | true, 0 => [(false, 0, 0, true, 0)]
    | _, _ => []
  else
    match used, prox with
    | false, 0 => [(false, 0, 0, false, 0), (false, 0, -1, false, 1)]
    | false, 1 => [(true, 1, 1, true, 2)]
    | false, 2 => [(false, -1, 0, false, 0)]
    | true, 0 => [(false, 0, 0, true, 0), (false, 0, -1, true, 1)]
    | true, 2 => [(false, -1, 0, true, 0)]
    | _, _ => []

def psiExp301 (psiMode : Nat) (ps0 : Bool × Nat) :
    Nat → List ((Bool × Nat) × List (Bool × Int × Int))
  | 0 => [(ps0, [])]
  | n + 1 =>
    (psiMoves301 psiMode ps0.1 ps0.2).flatMap fun (ic, wi, wj, u1, p1) =>
      (psiExp301 psiMode (u1, p1) n).map fun (psEnd, rest) =>
        (psEnd, (ic, wi, wj) :: rest)

def psiSeqTrans301 (nBef nAft e1Flag psiMode : Nat) :
    List ((Bool × Nat) × (Bool × Nat) × (Bool × Nat) × List (Bool × Int × Int) × List (Bool × Int × Int)) :=
  if e1Flag == 0 then
    [((false, 0), (false, 0), (false, 0),
      List.replicate nBef (false, 0, 0), List.replicate nAft (false, 0, 0))]
  else
    let pStates : List (Bool × Nat) :=
      if psiMode == 0 then [(false, 0), (true, 0)]
      else [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]
    pStates.flatMap fun psIn =>
      (psiExp301 psiMode psIn nBef).flatMap fun (psOr, mBef) =>
        (psiExp301 psiMode psOr nAft).map fun (psOut, mAft) =>
          (psIn, psOr, psOut, mBef, mAft)

def vertexCutFlags301 (psiMode : Nat) (psIn : Bool × Nat) (moves : List (Bool × Int × Int)) : List Int :=
  if psiMode != 3 then List.replicate (moves.length + 1) 0
  else
    let rec go (cur : Bool × Nat) : List (Bool × Int × Int) → List Int
      | [] => [cutVOf301 cur.2]
      | (ic, wi, wj) :: rest =>
        let nxt := (psiMoves301 psiMode cur.1 cur.2).find? (fun (ic2, wi2, wj2, _, _) =>
          ic2 == ic && wi2 == wi && wj2 == wj)
        match nxt with
        | some (_, _, _, u1, p1) => cutVOf301 cur.2 :: go (u1, p1) rest
        | none => [cutVOf301 cur.2]
    go psIn moves

/-- Merge-sort + dedup pure `Init` (`O(n log n)`, zero `partial`). -/
def mergeOrdAux {α : Type} [Ord α] : Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => acc.reverse ++ xs ++ ys
  | _ + 1, [], ys, acc => acc.reverse ++ ys
  | _ + 1, xs, [], acc => acc.reverse ++ xs
  | f + 1, x :: xs, y :: ys, acc =>
    match compare x y with
    | .lt => mergeOrdAux f xs (y :: ys) (x :: acc)
    | .gt => mergeOrdAux f (x :: xs) ys (y :: acc)
    | .eq => mergeOrdAux f xs ys (x :: acc)

def sortDedupAux {α : Type} [Ord α] : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | f + 1, xs =>
    let half := xs.length / 2
    let l := sortDedupAux f (xs.take half)
    let r := sortDedupAux f (xs.drop half)
    mergeOrdAux (l.length + r.length + 1) l r []

def sortDedupOrd {α : Type} [Ord α] (xs : List α) : Array α :=
  (sortDedupAux (xs.length + 1) xs).toArray

def allowedG301 (gBounds : List (Nat × Nat × Nat)) (earFm : List Nat)
    (gLo gmc gmt i g : Nat) : Bool :=
  let gbOk := match gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, lo, hi) => lo ≤ g && g ≤ hi
    | none => true
  gbOk && (if earFm.contains i then 1 ≤ g && g ≤ gmt else gLo ≤ g && g ≤ gmc)

structure BndTable301 where
  den : Int
  L : Int
  modeId : Nat
  psiMode : Nat
  pMap : K2Map V301 Int
  lxMap : K2Map E301 Int
  leMap : K2Map E301 Int
  p1Map : K2Map V301 Int
  p2Map : K2Map V301 Int
  psiMap : K2Map V301 Int
  deriving Inhabited

def BndTable301.pv (tb : BndTable301) (v : V301) : Int :=
  (tb.pMap.find? v).getD 0

def BndTable301.eLxLe (tb : BndTable301) (ftS ftO : Nat) (vu vv : V301)
    (od : Int := 0) (isCut : Bool := false) (wi wj : Int := 0) : Int × Int :=
  match d3EdgeTag tb.modeId tb.psiMode ftS ftO vu vv od isCut wi wj with
  | (some ek, sb) => (sb * (tb.lxMap.find? ek).getD 0, sb * (tb.leMap.find? ek).getD 0)
  | (none, _) => (0, 0)

def sortFace3 (a b c : Int × Int × Int) : Int × Int × Int × Int × Int × Int × Int × Int × Int :=
  let cmp3 (x y : Int × Int × Int) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))
  let (x0, x1) := if cmp3 a b then (a, b) else (b, a)
  let (x1, x2) := if cmp3 x1 c then (x1, c) else (c, x1)
  let (x0, x1) := if cmp3 x0 x1 then (x0, x1) else (x1, x0)
  (x0.1, x0.2.1, x0.2.2, x1.1, x1.2.1, x1.2.2, x2.1, x2.2.1, x2.2.2)

structure Collect301Acc where
  vs : K2Map V301 Unit
  es : K2Map E301 Unit
  os : K2Map V301 Unit
  deriving Inhabited

def Collect301Acc.addV (acc : Collect301Acc) (v : V301) : Collect301Acc :=
  match acc.vs.find? v with
  | some _ => acc
  | none => { acc with vs := acc.vs.insert v () }

def Collect301Acc.addO (acc : Collect301Acc) (o : V301) : Collect301Acc :=
  match acc.os.find? o with
  | some _ => acc
  | none => { acc with os := acc.os.insert o () }

def Collect301Acc.addE (acc : Collect301Acc) (modeId psiMode ftS ftO : Nat) (vu vv : V301)
    (od : Int) (isCut : Bool) (wi wj : Int) : Collect301Acc :=
  match d3EdgeTag modeId psiMode ftS ftO vu vv od isCut wi wj with
  | (some ek, _) =>
    match acc.es.find? ek with
    | some _ => acc
    | none => { acc with es := acc.es.insert ek () }
  | (none, _) => acc

structure TermBuilder301 where
  modeId : Nat
  psiMode : Nat
  e1Flag : Nat
  den : Int
  collectOnly : Bool
  tb : BndTable301
  coll : Collect301Acc
  fIdxMap : K2Map FaceKey Nat
  fList : Array FaceKey
  bIdxMap : K2Map BndKeyInt Nat
  bList : Array BndKeyInt
  deriving Inhabited

def TermBuilder301.regFace (st : TermBuilder301)
    (v0 v1 v2 : V301) (e0 e1 e2 : Int × Int) : Nat × Int × TermBuilder301 :=
  if st.collectOnly then (0, 0, st)
  else
    let p0 := st.tb.pv v0; let p1 := st.tb.pv v1; let p2 := st.tb.pv v2
    let c := min p0 (min p1 p2)
    let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
      sortFace3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
    let fk : FaceKey := ⟨st.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
    match st.fIdxMap.find? fk with
    | some idx => (idx, c, st)
    | none =>
      let idx := st.fList.size
      (idx, c, { st with fIdxMap := st.fIdxMap.insert fk idx, fList := st.fList.push fk })

def TermBuilder301.evalF (st : TermBuilder301)
    (v0 v1 v2 : V301)
    (ft0S ft0O : Nat) (e0u e0v : V301) (od0 : Int) (isCut0 : Bool) (w0i w0j : Int)
    (ft1S ft1O : Nat) (e1u e1v : V301) (od1 : Int)
    (ft2S ft2O : Nat) (e2u e2v : V301) (od2 : Int) :
    (Array Nat × Array Nat × Int) × TermBuilder301 :=
  if st.collectOnly then
    let c0 := st.coll.addV v0 |>.addV v1 |>.addV v2
    let c1 := c0.addE st.modeId st.psiMode ft0S ft0O e0u e0v od0 isCut0 w0i w0j
    let c2 := c1.addE st.modeId st.psiMode ft1S ft1O e1u e1v od1 false 0 0
    let c3 := c2.addE st.modeId st.psiMode ft2S ft2O e2u e2v od2 false 0 0
    ((#[], #[], 0), { st with coll := c3 })
  else
    let e0 := st.tb.eLxLe ft0S ft0O e0u e0v od0 isCut0 w0i w0j
    let e1 := st.tb.eLxLe ft1S ft1O e1u e1v od1
    let e2 := st.tb.eLxLe ft2S ft2O e2u e2v od2
    let (fi, ci, st') := st.regFace v0 v1 v2 e0 e1 e2
    ((#[fi], #[], ci), st')

def TermBuilder301.evalB (st : TermBuilder301) (oa ob : V301) (isCut : Bool) (wi wj : Int) :
    (Array Nat × Array Nat × Int) × TermBuilder301 :=
  if st.collectOnly then
    let c0 := st.coll.addV oa |>.addV ob |>.addO oa |>.addO ob
    let c1 := c0.addE st.modeId st.psiMode 4 0 oa ob 0 isCut wi wj -- SOO=4, BND=0
    ((#[], #[], 0), { st with coll := c1 })
  else
    let pi := st.tb.pv oa; let pj := st.tb.pv ob
    let (lx, le) := st.tb.eLxLe 4 0 oa ob 0 isCut wi wj
    let c := min pi pj
    let wpi : Int := if st.e1Flag != 0 then wi * (st.tb.psiMap.find? oa).getD 0 else 0
    let wpj : Int := if st.e1Flag != 0 then wj * (st.tb.psiMap.find? ob).getD 0 else 0
    let bk : BndKeyInt :=
      ⟨st.den, st.tb.L + c, pi - c, pj - c, lx, le,
       (st.tb.p1Map.find? oa).getD 0, (st.tb.p1Map.find? ob).getD 0,
       (st.tb.p2Map.find? oa).getD 0, (st.tb.p2Map.find? ob).getD 0,
       wpi, wpj, isCut⟩
    match st.bIdxMap.find? bk with
    | some idx => ((#[], #[idx], -c), st)
    | none =>
      let idx := st.bList.size
      ((#[], #[idx], -c), { st with bIdxMap := st.bIdxMap.insert bk idx, bList := st.bList.push bk })

@[inline] def mergeTerm (a b : Array Nat × Array Nat × Int) : Array Nat × Array Nat × Int :=
  (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 + b.2.2)

/-- Build exact cyclic DP transfer graph (or collect `(V, E, O)` role keys when `collectOnly = true`). -/
def evalLinkStep301 (meta_ : SkelMeta301) (tb : TermBuilder301) (e1Flag psiMode gMode : Nat)
    (iPrev iCur iNxt : Nat) (vsi vsn : V301) (sc sn : Nat × Nat) (ftIn : Nat)
    (isCapPrev isCapCur isCapNxt : Bool) (capOLPos capORPos capSideCur capSideNxt : Int)
    (hasPrev hasCur hasNxt : Bool) :
    List ((Bool × Nat) × (Bool × Nat) × (Array Nat × Array Nat × Int)) × TermBuilder301 :=
  let (gi, ti) := sc
  let (gn, tn) := sn
  let rIsCap := (isCapCur || isCapNxt) && !(isCapCur && !isCapNxt && gn == 1)
  let oRB :=
    if gi == 0 then meta_.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
    else if gn == 0 then meta_.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
    else meta_.o4 (if hasCur then iCur else 0) (if gi ≥ 2 then 1 else 0) (if gn ≥ 2 then 1 else 0) rIsCap capORPos
  let befDesc : List (V301 × V301 × V301 × Nat × Nat) :=
    if gi == 1 then
      let oLB :=
        if gMode == 0 then
          if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
          else meta_.oWide 0 0
        else if gMode == 2 then
          meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur)
        else
          if ti ≤ 1 then meta_.o4 (if hasPrev then iPrev else 0) (Int.ofNat ti) 0 (isCapPrev || isCapCur) capOLPos
          else meta_.oWide (Int.ofNat (ti - 2)) 0
      [(vsi, oLB, oRB, 5, 5)] -- SSO=5
    else if gi ≥ 2 then
      let mids := (List.range (gi - 1)).map fun m =>
        meta_.o3 (if hasCur then iCur else 0) (if m > 0 then 1 else 0) (if m < gi - 2 then 1 else 0) isCapCur capSideCur
      let inner := (List.range (gi - 2)).map fun k =>
        let m := k + 1
        (vsi, mids.getD (m - 1) default, mids.getD m default, 4, 4) -- SOO=4
      inner ++ [(vsi, mids.getD (gi - 2) default, oRB, 5, 4)]
    else []
  let aftDesc : List (V301 × V301 × V301 × Nat × Nat) :=
    if gn ≥ 2 then
      let o3f := meta_.o3 (if hasNxt then iNxt else 0) 0 (if gn ≥ 3 then 1 else 0) isCapNxt capSideNxt
      [(vsn, oRB, o3f, 4, 5)]
    else []
  let seqs := psiSeqTrans301 befDesc.length aftDesc.length e1Flag psiMode
  seqs.foldl (fun (acc, st) (psIn, psOr, psOut, mBef, mAft) =>
    let cvBef := vertexCutFlags301 psiMode psIn mBef
    let cvAft := vertexCutFlags301 psiMode psOr mAft
    let oR := oWithCut301 psiMode oRB (cutVOf301 psOr.2)
    let (tf0, st1) := st.evalF vsi oR vsn
      5 (if gn ≥ 1 then 4 else 5) oR vsn 0 false 0 0
      5 ftIn vsn vsi 0
      5 (if gi ≥ 1 then 4 else 5) vsi oR 0
    let (tBef, st2) := (List.zip befDesc mBef).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
      let oak := oWithCut301 psiMode oaB (cvBef.getD idx 0)
      let obk := oWithCut301 psiMode obB (cvBef.getD (idx + 1) 0)
      let (tb1, s1) := s.evalB oak obk ic wi wj
      let (tf1, s2) := s1.evalF vsk oak obk
        4 0 oak obk 0 ic wi wj
        4 ftr obk vsk 0
        4 ftl vsk oak 0
      (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tf0, st1)
    let (tAft, st3) := (List.zip aftDesc mAft).zipIdx.foldl (fun (tm, s) (((vsk, oaB, obB, ftr, ftl), (ic, wi, wj)), idx) =>
      let oak := oWithCut301 psiMode oaB (cvAft.getD idx 0)
      let obk := oWithCut301 psiMode obB (cvAft.getD (idx + 1) 0)
      let (tb1, s1) := s.evalB oak obk ic wi wj
      let (tf1, s2) := s1.evalF vsk oak obk
        4 0 oak obk 0 ic wi wj
        4 ftr obk vsk 0
        4 ftl vsk oak 0
      (mergeTerm tm (mergeTerm tb1 tf1), s2)) (tBef, st2)
    ((psIn, psOut, tAft) :: acc, st3)) ([], tb)

def collectSkelUniv301 (cert : K301FullCert) (sk : Skel301) (st0 : TermBuilder301) : TermBuilder301 :=
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let gMaxAll := max cert.gmc cert.gmt
  let states := d3States cert.modeId gMaxAll
  let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let st1 := (List.range sk.d).foldl (fun s dj =>
    let c := s.coll.addV (meta_.dv.getD dj default)
    { s with coll := c }) st0
  let st2 := sk.dddEdgeNbrs.foldl (fun s (d0, d1, d2, f12, f20, f01) =>
    let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
    (s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0).2) st1
  let st3 := (List.range K).foldl (fun s i =>
    let iprev := (i + K - 1) % K; let inext := (i + 1) % K
    let isEar := meta_.earFu.contains i || meta_.earFm.contains i
    states.foldl (fun sA sc =>
      if !allow i sc.1 then sA
      else
        let vsi := meta_.sv i sc.1
        let sB := { sA with coll := sA.coll.addV vsi }
        let sC := (sk.sddEdgeNbrs.getD i #[]).foldl (fun sX (du, dvi, fd, fsv, fsu) =>
          let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
          (sX.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0).2) sB
        (d3NextStates cert.modeId gMaxAll sc).foldl (fun sD sn =>
          if !allow inext sn.1 then sD
          else
            let vsn := meta_.sv inext sn.1
            let sE :=
              if isEar then sD
              else match meta_.dssAtFull.getD i none with
                | none => sD
                | some u =>
                  let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                  let rs := sk.dssRightIsSdd.getD u false
                  let ls := sk.dssLeftIsSdd.getD u false
                  (sD.evalF vsi vsn dvj
                    2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                    2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                    2 5 vsi vsn 0).2
            (evalLinkStep301 meta_ sE cert.e1Flag cert.psiMode cert.modeId iprev i inext vsi vsn sc sn
              (meta_.ssoInnerFt.getD i 2) false false false 0 0 0 0 true true true).2) sC) s) st2
  let st4 := meta_.ears.foldl (fun s (rep, fu, fm, fv) =>
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    (List.range (cert.gmc + 1)).foldl (fun s1 gf =>
      if gf < gLo || !allow fu gf then s1
      else
        let vsu := meta_.sv fu gf
        (List.range cert.gmt).foldl (fun s2 gm0 =>
          let gm := gm0 + 1
          if !allow fm gm then s2
          else
            let vsm := meta_.sv fm gm
            (List.range (cert.gmc + 1)).foldl (fun s3 gv =>
              if gv < gLo || !allow fv gv then s3
              else
                let vsv := meta_.sv fv gv
                let s4 := (s3.evalF vsu vsv dvj
                  2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
                  2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
                  2 6 vsu vsv 0).2
                (s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0).2) s2) s1) s) st3
  if cert.c2Flag == 0 then st4
  else
    (List.range K).foldl (fun s i =>
      let iprev := (i + K - 1) % K; let inext := (i + 1) % K
      let dvj := meta_.dv.getD (sk.dssDeep.getD i 0) default
      let rs := sk.dssRightIsSdd.getD i false
      let ls := sk.dssLeftIsSdd.getD i false
      states.foldl (fun sA sc =>
        if !allow i sc.1 then sA
        else
          let vsi := meta_.sv i sc.1
          [0, 1].foldl (fun sB diag =>
            (d3NextStates cert.modeId gMaxAll sc).foldl (fun sC sA_ =>
              let gA := sA_.1
              if gA < gLo || cert.gmt < gA then sC
              else
                let vA := meta_.svCap 1 gA diag
                let sC1 := (evalLinkStep301 meta_ sC 0 0 cert.modeId iprev i 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false).2
                (d3NextStates cert.modeId gMaxAll sA_).foldl (fun sD sB_ =>
                  let gB := sB_.1
                  if gB < gLo || cert.gmt < gB then sD
                  else
                    let vB := meta_.svCap 2 gB diag
                    let sD1 := (evalLinkStep301 meta_ sD 0 0 cert.modeId i 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false).2
                    let sD2 := { sD1 with coll := sD1.coll.addV vA |>.addV vB }
                    (d3NextStates cert.modeId gMaxAll sB_).foldl (fun sE sn =>
                      if !allow inext sn.1 then sE
                      else
                        let vsn := meta_.sv inext sn.1
                        let sE1 := (evalLinkStep301 meta_ sE 0 0 cert.modeId 0 i inext vB vsn sB_ sn 6 true true false 2 3 2 0 false true true).2
                        let sE2 := (sE1.evalF vsi vsn dvj
                          2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD i 0) false 0 0
                          2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD i 0)
                          2 6 vsi vsn 0).2
                        if diag == 0 then
                          let sE3 := (sE2.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0).2
                          (sE3.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0).2
                        else
                          let sE3 := (sE2.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0).2
                          (sE3.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0).2) sD2) sC1) sB) sA) s) st4

def collectKeys301 {α : Type} (m : K2Map α Unit) : List α :=
  m.buckets.foldl (fun acc ent =>
    match ent with
    | some (k, _) => k :: acc
    | none => acc) []

abbrev RawEdge301 := Nat × Nat × Nat × Nat × Bool × Nat × Bool × Nat × Bool × Bool × Nat × Nat × (Array Nat × Array Nat × Int)

def buildCapEdges301 (cert : K301FullCert) (sk : Skel301) (meta_ : SkelMeta301) (tb : BndTable301)
    (gLo : Nat) (gMaxAll : Nat) (allow : Nat → Nat → Bool) (scIdx : Nat × Nat → Nat)
    (pCur pPrev pNxt : Nat) (sc : Nat × Nat) (baseSdd : Array Nat × Array Nat × Int)
    (esIn : List RawEdge301) (sIn : TermBuilder301) : List RawEdge301 × TermBuilder301 :=
  let vsi := meta_.sv pCur sc.1
  let dvj := meta_.dv.getD (sk.dssDeep.getD pCur 0) default
  let rs := sk.dssRightIsSdd.getD pCur false
  let ls := sk.dssLeftIsSdd.getD pCur false
  [0, 1].foldl (fun (ec, sC) diag =>
    (d3NextStates cert.modeId gMaxAll sc).foldl (fun (ec1, s1) sA_ =>
      let gA := sA_.1
      if gA < gLo || cert.gmt < gA then (ec1, s1)
      else
        let vA := meta_.svCap 1 gA diag
        let (l1s, s2) := evalLinkStep301 meta_ s1 0 0 cert.modeId pPrev pCur 0 vsi vA sc sA_ 6 false false true 0 1 0 1 true true false
        let l1Tm := match l1s.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
        (d3NextStates cert.modeId gMaxAll sA_).foldl (fun (ec2, s3) sB_ =>
          let gB := sB_.1
          if gB < gLo || cert.gmt < gB then (ec2, s3)
          else
            let vB := meta_.svCap 2 gB diag
            let (l2s, s4) := evalLinkStep301 meta_ s3 0 0 cert.modeId pCur 0 0 vA vB sA_ sB_ 6 false true true 1 2 1 2 true false false
            let l2Tm := match l2s.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
            let vAbPay : Int := -2 * tb.pv vA - 2 * tb.pv vB
            (d3NextStates cert.modeId gMaxAll sB_).foldl (fun (ec3, s5) sn =>
              if !allow pNxt sn.1 then (ec3, s5)
              else
                let vsn := meta_.sv pNxt sn.1
                let (l3s, s6) := evalLinkStep301 meta_ s5 0 0 cert.modeId 0 pCur pNxt vB vsn sB_ sn 6 true true false 2 3 2 0 false true true
                let l3Tm := match l3s.head? with | some (_, _, tm) => tm | none => (#[], #[], 0)
                let (dssC, s7) := s6.evalF vsi vsn dvj
                  2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD pCur 0) false 0 0
                  2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD pCur 0)
                  2 6 vsi vsn 0
                let (s12, s8) :=
                  if diag == 0 then
                    let (t1, sa) := s7.evalF vsi vB vsn 6 5 vB vsn 0 false 0 0 6 2 vsn vsi 0 6 6 vsi vB 0
                    let (t2, sb) := sa.evalF vsi vA vB 6 5 vA vB 0 false 0 0 6 6 vB vsi 0 6 5 vsi vA 0
                    (mergeTerm t1 t2, sb)
                  else
                    let (t1, sa) := s7.evalF vsi vA vsn 6 6 vA vsn 0 false 0 0 6 2 vsn vsi 0 6 5 vsi vA 0
                    let (t2, sb) := sa.evalF vA vB vsn 6 5 vB vsn 0 false 0 0 6 6 vsn vA 0 6 5 vA vB 0
                    (mergeTerm t1 t2, sb)
                let tot := mergeTerm (mergeTerm (mergeTerm baseSdd dssC) s12)
                             (mergeTerm (mergeTerm l1Tm l2Tm) (mergeTerm l3Tm (#[], #[], vAbPay)))
                ((scIdx sc, scIdx sn, sc.1, sn.1, false, 0, false, 0, false, true, gA + gB, 0, tot) :: ec3, s8)) (ec2, s4)) (ec1, s2)) (ec, sC)) (esIn, sIn)

/-- Build exact `FixedSkeletonDPCert` (with online-evaluated K2 bounds!) for one cyclic DP item,
    then run `checkFixedSkeletonDPBucketed`. -/
def buildAndCheckItem301 (cert : K301FullCert) (sk : Skel301) (tb : BndTable301)
    (mother : K301FullMother) (item : K301FullItem)
    (memo : K2Memo) (tolOrd tolCut : Int) : Option (Bool × K2Memo) := do
  let meta_ := mkSkelMeta301 sk cert.modeId
  let K := sk.K
  let gLo := if cert.modeId == 2 then 1 else 0
  let gMaxAll := max cert.gmc cert.gmt
  let states := d3States cert.modeId gMaxAll
  let allow := fun i g => allowedG301 cert.gBounds meta_.earFm gLo cert.gmc cert.gmt i g
  let fu0 := match meta_.ears[0]? with | some (_, fu, _, _) => fu | none => 0
  let ring := Array.ofFn fun t : Fin K => (fu0 + t.val) % K
  let st0 : TermBuilder301 :=
    { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
      collectOnly := false, tb, coll := ⟨K2Map.empty 16, K2Map.empty 16, K2Map.empty 16⟩,
      fIdxMap := K2Map.empty 1024, fList := #[], bIdxMap := K2Map.empty 512, bList := #[] }
  let fixedPi0 : Int := -2 * tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * tb.pv (meta_.dv.getD dj default)) 0
  let (fixedTerm, st1) := sk.dddEdgeNbrs.foldl (fun (tm, s) (d0, d1, d2, f12, f20, f01) =>
    let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
    let (tf, s') := s.evalF v0 v1 v2 1 f12 v1 v2 0 false 0 0 1 f20 v2 v0 0 1 f01 v0 v1 0
    (mergeTerm tm tf, s')) ((#[], #[], fixedPi0), st0)
  let (nodeSdd, st2) := (List.range K).foldl (fun (arr, s) i =>
    let (row, s') := (List.range (gMaxAll + 1)).foldl (fun (rw, sx) g =>
      if g < gLo || !allow i g then (rw.push none, sx)
      else
        let vsi := meta_.sv i g
        let (tm, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
          let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
          let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 false 0 0 3 fsv vv vsi 0 3 fsu vsi vu 0
          (mergeTerm t0 tf, sr')) ((#[], #[], -2 * tb.pv vsi), sx)
        (rw.push (some tm), sy)) (#[], s)
    (arr.push row, s')) (#[], st1)
  let stateArr := states.toArray
  let scIdx (sc : Nat × Nat) : Nat :=
    match states.findIdx? (· == sc) with | some k => k | none => 0
  let (earCoreByFm, st3) := meta_.ears.foldl (fun (tbl, s) (rep, fu, fm, fv) =>
    let dvj := meta_.dv.getD (sk.dssDeep.getD rep 0) default
    let rs := sk.dssRightIsSdd.getD rep false
    let ls := sk.dssLeftIsSdd.getD rep false
    let (entries, s') := (List.range (cert.gmc + 1)).foldl (fun (e1, s1) gf =>
      if gf < gLo || !allow fu gf then (e1, s1)
      else
        let vsu := meta_.sv fu gf
        (List.range cert.gmt).foldl (fun (e2, s2) gm0 =>
          let gm := gm0 + 1
          if !allow fm gm then (e2, s2)
          else
            let vsm := meta_.sv fm gm
            (List.range (cert.gmc + 1)).foldl (fun (e3, s3) gv =>
              if gv < gLo || !allow fv gv then (e3, s3)
              else
                let vsv := meta_.sv fv gv
                let (t1, s4) := s3.evalF vsu vsv dvj
                  2 (if rs then 3 else 2) vsv dvj (meta_.dssOdR.getD rep 0) false 0 0
                  2 (if ls then 3 else 2) dvj vsu (meta_.dssOdL.getD rep 0)
                  2 6 vsu vsv 0
                let (t2, s5) := s4.evalF vsu vsm vsv 6 5 vsm vsv 0 false 0 0 6 2 vsv vsu 0 6 5 vsu vsm 0
                ((gf, gm, gv, mergeTerm t1 t2) :: e3, s5)) (e2, s2)) (e1, s1)) ([], s)
    (tbl.set! fm entries, s')) (Array.replicate K [], st2)
  let (rawSteps, st4) := (List.range K).foldl (fun (stepsArr, s) t =>
    let pCur := ring.getD t 0
    let pPrev := (pCur + K - 1) % K
    let pNxt := (pCur + 1) % K
    let isEarStep := meta_.earFu.contains pCur || meta_.earFm.contains pCur
    let isFm := meta_.earFm.contains pCur
    let (edgesT, s') := states.foldl (fun (es, sA) sc =>
      if !allow pCur sc.1 then (es, sA)
      else
        let vsi := meta_.sv pCur sc.1
        let baseSdd := ((nodeSdd.getD pCur #[]).getD sc.1 none).getD (#[], #[], 0)
        let (es1, sB) := (d3NextStates cert.modeId gMaxAll sc).foldl (fun (e1, s1) sn =>
          if !allow pNxt sn.1 then (e1, s1)
          else
            let vsn := meta_.sv pNxt sn.1
            let (baseV, s2) :=
              if isEarStep then (baseSdd, s1)
              else match meta_.dssAtFull.getD pCur none with
                | none => (baseSdd, s1)
                | some u =>
                  let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                  let rs := sk.dssRightIsSdd.getD u false
                  let ls := sk.dssLeftIsSdd.getD u false
                  let (tf, s2') := s1.evalF vsi vsn dvj
                    2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0) false 0 0
                    2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                    2 5 vsi vsn 0
                  (mergeTerm baseSdd tf, s2')
            let (links, s3) := evalLinkStep301 meta_ s2 cert.e1Flag cert.psiMode cert.modeId pPrev pCur pNxt vsi vsn sc sn
              (meta_.ssoInnerFt.getD pCur 2) false false false 0 0 0 0 true true true
            let e2 := links.foldl (fun acc (psIn, psOut, lv) =>
              let tm0 := mergeTerm baseV lv
              let isCut := !psIn.1 && psOut.1
              if isFm then
                (earCoreByFm.getD pCur []).foldl (fun a2 (gf, gm, gv, ect) =>
                  if gm == sc.1 && gv == sn.1 then
                    (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, gf, mergeTerm tm0 ect) :: a2
                  else a2) acc
              else
                (scIdx sc, scIdx sn, sc.1, sn.1, psIn.1, psIn.2, psOut.1, psOut.2, isCut, false, 0, 0, tm0) :: acc) e1
            (e2, s3)) (es, sA)
        if cert.c2Flag == 0 then (es1, sB)
        else buildCapEdges301 cert sk meta_ tb gLo gMaxAll allow scIdx pCur pPrev pNxt sc baseSdd es1 sB) ([], s)
    (stepsArr.push edgesT.toArray, s')) (#[], st3)
  -- Evaluate ALL unique used FaceKeys & BndKeys ONLINE via fast VoronoiK2 (with memo!)
  let (faceBounds, memo1) ← st4.fList.foldlM (fun (arr, m) fk => do
    let (v, m') ← m.getOrEvalFace fk tolOrd
    some (arr.push v, m')) (#[], memo)
  let (bndBounds, memo2) ← st4.bList.foldlM (fun (arr, m) bk => do
    let (v, m') ← m.getOrEvalBndInt cert.uNum cert.uDen bk tolOrd tolCut
    some (arr.push v, m')) (#[], memo1)
  -- Wait: for `c2Flag == 1`, multiple `(gA, gB, diag)` share `(src, dst, gAdd)`, keep ONLY the max-weight one per step (sound & 10x faster DP!)
  let toEdge (e : Nat × Nat × Nat × Nat × Bool × Nat × Bool × Nat × Bool × Bool × Nat × Nat × (Array Nat × Array Nat × Int)) : DPTransEdge :=
    let (sl, dl, gc, gn, su, sp, du, dp, ic, icp, cba, ecg, tm) := e
    { srcLocal := sl, dstLocal := dl, gCur := gc, gNext := gn,
      srcE1Used := su, srcE1Prox := sp, dstE1Used := du, dstE1Prox := dp,
      isCutStep := ic, isCapStep := icp, capBAdd := cba, earCarryG := ecg,
      tableTerms := #[⟨tm.1, tm.2.1, tm.2.2⟩] }
  let stepEdges := rawSteps.map fun arr =>
    -- Keep exact max weight for duplicate transition keys `(sl, dl, su, sp, du, dp, icp, cba, ecg)`
    let evalW (tm : Array Nat × Array Nat × Int) : Int :=
      let fs := (sumBoundIdxsArr faceBounds tm.1).getD 0
      let bs := (sumBoundIdxsArr bndBounds tm.2.1).getD 0
      fs + bs + (if tm.2.2 == 0 then 0 else upperPiRat tm.2.2 cert.den)
    let bestMap := arr.foldl (fun (mp : K2Map (Array Int) (Int × DPTransEdge)) e =>
      let (sl, dl, _, _, su, sp, du, dp, _, icp, cba, ecg, tm) := e
      let key : Array Int := #[Int.ofNat sl, Int.ofNat dl, if su then 1 else 0, Int.ofNat sp,
                               if du then 1 else 0, Int.ofNat dp, if icp then 1 else 0,
                               Int.ofNat cba, Int.ofNat ecg]
      let w := evalW tm
      match mp.find? key with
      | some (oldW, _) => if w > oldW then mp.insert key (w, toEdge e) else mp
      | none => mp.insert key (w, toEdge e)) (K2Map.empty (max 64 arr.size))
    bestMap.buckets.foldl (fun acc ent =>
      match ent with | some (_, (_, ed)) => acc.push ed | none => acc) #[]
  let B0 := cert.B - (if cert.e1Flag != 0 then 1 else 0)
  let startStates := (List.range stateArr.size).foldl (fun acc idx =>
    let sc := stateArr.getD idx (0, 0)
    if gLo ≤ sc.1 && sc.1 ≤ cert.gmc && sc.1 ≤ B0 && allow ring[0]! sc.1 then
      acc.push (idx, sc.1)
    else acc) #[]
  let posLo := Array.ofFn fun t : Fin K =>
    let i := ring.getD t.val 0
    match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, lo, _) => lo
    | none => if meta_.earFm.contains i then max 1 gLo else gLo
  let posHi := Array.ofFn fun t : Fin K =>
    let i := ring.getD t.val 0
    match cert.gBounds.find? (fun (idx, _, _) => idx == i) with
    | some (_, _, hi) => hi
    | none => if meta_.earFm.contains i then cert.gmt else cert.gmc
  let isOrd := Array.ofFn fun t : Fin K => sk.hShell.getD (ring.getD t.val 0) 0 == 3
  let rotEarFu := (List.range K).filter fun t => meta_.earFu.contains (ring.getD t 0)
  let rotEarFm := (List.range K).filter fun t => meta_.earFm.contains (ring.getD t 0)
  let rotGBounds := cert.gBounds.filterMap fun (idx, lo, hi) =>
    (List.range K).find? (fun t => ring.getD t 0 == idx) |>.map fun t => (t, lo, hi)
  let s301Mode : Schema301Mode := if cert.modeId == 3 then .pos else .oPort
  let psiM : PsiMode := if cert.psiMode == 0 then .off else .cutEp
  let dpCert : FixedSkeletonDPCert := {
    schemaMode := .schema301 s301Mode cert.cSS (cert.c2Flag != 0) (cert.e1Flag != 0) psiM (cert.noOrd00 != 0) rotGBounds
    nTarget := cert.nTarget, BFull := cert.B, K, d := cert.d, den := cert.den, kTables := 1
    filter := {
      K, B0, gLo, gHi := cert.gmc, gMaxTip := cert.gmt,
      c2Flag := cert.c2Flag != 0, e1Flag := cert.e1Flag != 0, psiMode := psiM,
      posLo, posHi, isOrd, earFu := rotEarFu, earFm := rotEarFm,
      reqHasZero := none, reqDegS5 := none, reqNonportZ := none, reqMaxG2 := none,
      reqNoOrd00 := if cert.noOrd00 != 0 then some true else none,
      reqNoOrd000 := none, exclWords := []
    }
    startStates
    motherTables := #[⟨mother.L, mother.p, mother.lx, mother.le, mother.p1, mother.p2, mother.psi⟩]
    tableDiffs := #[(0, ⟨item.dL, item.dp, item.dlx, item.dle, item.dp1, item.dp2, item.dpsi⟩)]
    faceBounds, bndBounds
    fixedTerms := #[⟨fixedTerm.1, fixedTerm.2.1, fixedTerm.2.2⟩]
    stepEdges
  }
  let ok := checkFixedSkeletonDPBucketed dpCert
  some (ok, memo2)

/-- Complete online-K2 cyclic DP verifier:
    1. Validates header, `OFFICIAL_U` (`218039432/10^9`), `c_ss`, `c2`, `e1`, `psi`, `no00`, `g_bounds`.
    2. Computes canonical sorted `(V_u, E_u, O_u)` per mother and checks all mother slot sizes.
    3. Applies inherit-not-zero sparse diffs for every item.
    4. Evaluates EVERY needed `J` / `C_ORD` / `C_ADJ` / `C_CUT` bound online via fast `VoronoiK2` (`S = 2^64`).
    5. Runs the FULL `checkFixedSkeletonDPBucketed` across all `startStates`, `proxOpts`, and `stepEdges`. -/
@[noinline] def checkK301FullWithMemo (data : Array Int) (memo0 : K2Memo)
    (tolOrd : Int := S / 50000) (tolCut : Int := S / 1000) : Option (Nat × Nat × K2Memo) := do
  let cert ← decodeK301FullCert data
  if cert.d != 3 || cert.nTarget != cert.B + cert.K + cert.d || cert.den ≤ 0 then none
  else if cert.uNum != 218039432 || cert.uDen != 1000000000 then none
  else if cert.cSS > 2 || cert.c2Flag > 1 || cert.e1Flag > 1 || cert.noOrd00 > 1 then none
  else if cert.c2Flag != 0 && (cert.cSS > 0 || cert.e1Flag > 0) then none
  else if cert.e1Flag != 0 && cert.cSS > 1 then none
  else if cert.psiMode != 0 && cert.psiMode != 3 then none
  else if cert.e1Flag == 0 && cert.psiMode != 0 then none
  else if cert.modeId != 1 && cert.modeId != 3 then none
  else if cert.noOrd00 != 0 && (cert.cSS > 0 || cert.c2Flag > 0) then none
  else if cert.skels.isEmpty || cert.items.size != cert.skels.size then none
  else if !cert.gBounds.isEmpty && cert.c2Flag != 0 then none
  else
    -- Group items by mother_id and verify skel bijection
    let mut seenSk := Array.replicate cert.skels.size false
    let mut byMother := Array.replicate cert.mothers.size ([] : List Nat)
    for it in cert.items do
      if it.skIdx ≥ cert.skels.size || seenSk.getD it.skIdx true || it.mid ≥ cert.mothers.size then
        none
      seenSk := seenSk.set! it.skIdx true
      byMother := byMother.set! it.mid (it.skIdx :: byMother.getD it.mid [])
    -- Build canonical sorted (V_u, E_u, O_u) per mother
    let mut motherUniv : Array (Array V301 × Array E301 × Array V301) := #[]
    for mid in [0:cert.mothers.size] do
      let skIdxs := byMother.getD mid []
      let initSt : TermBuilder301 :=
        { modeId := cert.modeId, psiMode := cert.psiMode, e1Flag := cert.e1Flag, den := cert.den,
          collectOnly := true,
          tb := ⟨cert.den, 0, cert.modeId, cert.psiMode, K2Map.empty 16, K2Map.empty 16, K2Map.empty 16,
                 K2Map.empty 16, K2Map.empty 16, K2Map.empty 16⟩,
          coll := ⟨K2Map.empty 256, K2Map.empty 512, K2Map.empty 256⟩,
          fIdxMap := K2Map.empty 16, fList := #[], bIdxMap := K2Map.empty 16, bList := #[] }
      let finSt := skIdxs.foldl (fun s ski => collectSkelUniv301 cert (cert.skels.getD ski default) s) initSt
      let Vu := sortDedupOrd (collectKeys301 finSt.coll.vs)
      let Eu := sortDedupOrd (collectKeys301 finSt.coll.es)
      let Ou := sortDedupOrd (collectKeys301 finSt.coll.os)
      let mt := cert.mothers.getD mid default
      let expPsi := if cert.psiMode == 0 then 0 else Ou.size
      if mt.p.size != Vu.size || mt.lx.size != Eu.size || mt.le.size != Eu.size ||
         mt.p1.size != Ou.size || mt.p2.size != Ou.size || mt.psi.size != expPsi then
        none
      motherUniv := motherUniv.push (Vu, Eu, Ou)
    -- Run EVERY item online via fast VoronoiK2 + checkFixedSkeletonDPBucketed
    let mut memo := memo0
    for it in cert.items do
      let mt := cert.mothers.getD it.mid default
      let (Vu, Eu, Ou) := motherUniv.getD it.mid (#[], #[], #[])
      let p' ← applySparseDelta mt.p it.dp
      let lx' ← applySparseDelta mt.lx it.dlx
      let le' ← applySparseDelta mt.le it.dle
      let p1' ← applySparseDelta mt.p1 it.dp1
      let p2' ← applySparseDelta mt.p2 it.dp2
      let psi' ← applySparseDelta mt.psi it.dpsi
      let fillV (ks : Array V301) (vs : Array Int) : K2Map V301 Int :=
        (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0)) (K2Map.empty (max 32 ks.size))
      let fillE (ks : Array E301) (vs : Array Int) : K2Map E301 Int :=
        (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0)) (K2Map.empty (max 32 ks.size))
      let tb : BndTable301 :=
        { den := cert.den, L := mt.L + it.dL, modeId := cert.modeId, psiMode := cert.psiMode,
          pMap := fillV Vu p', lxMap := fillE Eu lx', leMap := fillE Eu le',
          p1Map := fillV Ou p1', p2Map := fillV Ou p2',
          psiMap := if cert.psiMode == 0 then K2Map.empty 16 else fillV Ou psi' }
      let (ok, memo') ← buildAndCheckItem301 cert (cert.skels.getD it.skIdx default) tb mt it memo tolOrd tolCut
      if !ok then none
      memo := memo'
    some (cert.mothers.size, cert.items.size, memo)

@[noinline] def checkK301FullFromArray (data : Array Int) : Bool :=
  (checkK301FullWithMemo data (K2Memo.empty 4096 2048)).isSome

end VoronoiK3

/-! ## Section 5: `VoronoiK3B` — Unified 2-Deep Sector DP (`z_mode = 1` Only, `TwoDeepSectorDP`) -/

namespace VoronoiK3B

open IntStream
open VoronoiK2

/-- Active two-sector DP feature flags (inactive bits `8` and `16` are strictly forbidden). -/
def flagSecTag : Nat := 1
def flagXySplit : Nat := 2
def flagTieC6Ie : Nat := 4
def flagKeepO3Gb : Nat := 32

@[inline] def validD2Flags (flags : Nat) : Bool :=
  (flags &&& 24) == 0 && flags < 64

@[inline] def hasSecTag (flags : Nat) : Bool := (flags &&& flagSecTag) != 0
@[inline] def hasXySplit (flags : Nat) : Bool := (flags &&& flagXySplit) != 0
@[inline] def hasTieC6Ie (flags : Nat) : Bool := (flags &&& flagTieC6Ie) != 0
@[inline] def hasKeepO3Gb (flags : Nat) : Bool := (flags &&& flagKeepO3Gb) != 0

structure D2TableEntry where
  motherId : Nat
  delta : List (Nat × Int)
  deriving Inhabited

def materializeD2Table (mothers : Array (Array Int)) (entry : D2TableEntry) :
    Option (Array Int) :=
  if mothers.size ≤ entry.motherId then none
  else VoronoiK3.applySparseDelta (mothers.getD entry.motherId #[]) entry.delta

structure D2Bucket where
  a0 : Nat
  a1 : Nat
  L0 : Nat
  L1 : Nat
  gX : Nat
  gY : Nat
  deriving DecidableEq, Inhabited

def D2Bucket.mirrorSwap (b : D2Bucket) : D2Bucket := ⟨b.a1, b.a0, b.L1, b.L0, b.gY, b.gX⟩
def D2Bucket.mirrorAxis (b : D2Bucket) : D2Bucket := ⟨b.a1, b.a0, b.L1, b.L0, b.gX, b.gY⟩
def D2Bucket.mirrorPorts (b : D2Bucket) : D2Bucket := ⟨b.a0, b.a1, b.L0, b.L1, b.gY, b.gX⟩

def D2Bucket.isCanonical (b : D2Bucket) : Bool :=
  decide (b.a0 ≤ b.a1) &&
  (if b.a0 == b.a1 then decide (b.gX ≤ b.gY) else true) &&
  (if b.a0 == b.a1 && b.gX == b.gY then decide (b.L0 ≤ b.L1) else true)

def D2Bucket.canonicalize (b : D2Bucket) : D2Bucket :=
  let b1 := if b.a0 ≤ b.a1 then b else b.mirrorAxis
  let b2 := if b1.a0 == b1.a1 && b1.gY < b1.gX then b1.mirrorPorts else b1
  if b2.a0 == b2.a1 && b2.gX == b2.gY && b2.L1 < b2.L0 then b2.mirrorAxis else b2

structure D2Eq8Row where
  k : Nat
  aNum : Int
  b0Num : Int
  cNum : Int
  dLoRaw : Int
  dHiRaw : Int
  depth : Nat
  deriving Inhabited

def checkD2Eq8Row (B0 : Nat) (eqDen : Int) (row : D2Eq8Row) : Bool :=
  0 < eqDen &&
  1 ≤ row.k && 2 * row.k ≤ B0 &&
  0 ≤ row.cNum &&
  0 ≤ row.dLoRaw && row.dLoRaw ≤ row.dHiRaw &&
  if row.dLoRaw == 0 then
    row.aNum == 0 && row.b0Num ≤ 0 && row.cNum == 0
  else
    let aIv := FixedIv.ofFrac row.aNum eqDen
    let b0Iv := FixedIv.ofFrac row.b0Num eqDen
    let cIv := FixedIv.ofFrac row.cNum eqDen
    checkEq8Interval aIv b0Iv cIv row.depth ⟨⟨row.dLoRaw, row.dHiRaw⟩⟩

structure D2GamEntry where
  bktIdx : Nat
  uX : Nat
  uY : Nat
  side : Nat
  k : Nat
  wa100 : Nat
  wb100 : Nat
  wc100 : Nat
  wd100 : Nat
  gInt : Int
  deriving Inhabited

def checkD2GamEntry (bkts : Array D2Bucket) (eq8Rows : Array D2Eq8Row) (g : D2GamEntry) : Bool :=
  g.bktIdx < bkts.size &&
  0 ≤ g.gInt &&
  0 < g.wa100 && 0 < g.wb100 && 0 < g.wc100 && 0 < g.wd100 &&
  g.wa100 + g.wb100 + g.wc100 + g.wd100 == 100 &&
  (let b := bkts.getD g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩
   let k0 := (b.gX - g.uX) + b.L0 + g.uY
   let k1 := g.uX + b.L1 + (b.gY - g.uY)
   g.uX ≤ b.gX && g.uY ≤ b.gY &&
   ((g.side == 0 && g.k == k0 && k0 ≤ k1) ||
    (g.side == 1 && g.k == k1 && k1 ≤ k0)) &&
   anyArray eq8Rows (fun r => r.k == g.k))

inductive D2BlockKind where
  | c2
  | c4
  | c6 (diag : Bool)
  deriving DecidableEq, Inhabited

structure D2NodeFlux where
  eCur : Nat
  hasH3 : Bool
  fluxVec : Array Int
  deriving Inhabited

def vecAdd (a b : Array Int) : Array Int :=
  Array.ofFn fun i : Fin a.size => a[i] + b.getD i.val 0

def vecZero (n : Nat) : Array Int :=
  Array.replicate n 0

def vecEq (a b : Array Int) : Bool :=
  a.size == b.size && allIdx a.size fun i => a.getD i 0 == b.getD i 0

structure D2CutOption where
  ordFaceIdx : Nat
  ordBndIdx : Nat
  cutFaceIdx : Nat
  cutBndIdx : Nat
  deriving Inhabited

structure D2SectorTrans where
  src : Nat
  dst : Nat
  blockKind : D2BlockKind
  faceIdxs : Array Nat
  bndIdxs : Array Nat
  cutOpts : Array D2CutOption
  piAngleNum : Int
  fluxDelta : Array Int
  deriving Inhabited

structure D2EndpointFan where
  faceIdxs : Array Nat
  bndIdxs : Array Nat
  cutOpts : Array D2CutOption
  fluxDelta : Array Int
  deriving Inhabited

structure D2JoinSpec where
  end0 : Nat
  end1 : Nat
  fanXIdx : Nat
  fanYIdx : Nat
  deriving Inhabited

structure D2BucketDP where
  bucket : D2Bucket
  eTot : Nat
  portGe3 : Bool
  tableEntryId : Nat
  baseFaceIdxs : Array Nat
  basePiAngleNum : Int
  baseB0Raw : Int
  baseFlux : Array Int
  sec0Nodes : Array D2NodeFlux
  sec0Trans : Array D2SectorTrans
  sec1Nodes : Array D2NodeFlux
  sec1Trans : Array D2SectorTrans
  fansX : Array D2EndpointFan
  fansY : Array D2EndpointFan
  joins : Array D2JoinSpec
  deriving Inhabited

structure D2BundleCert where
  nTarget : Nat
  B : Nat
  K : Nat
  den : Int
  eqDen : Int
  gMaxCore : Nat
  gMaxTip : Nat
  gMinMax : Nat
  allowC4 : Bool
  allowC6 : Bool
  e1Flag : Bool
  flags : Nat
  exclBkts : List D2Bucket
  eq8Rows : Array D2Eq8Row
  gamEntries : Array D2GamEntry
  motherTables : Array (Array Int)
  tableEntries : Array D2TableEntry
  faceBounds : Array Int
  bndOrdBounds : Array Int
  bndCutBounds : Array Int
  bucketDPs : Array D2BucketDP
  deriving Inhabited

def maxCutUpgradeAux (faceBounds bndOrdBounds bndCutBounds : Array Int)
    (opts : Array D2CutOption) (i : Nat) (best : Int) : Option Int :=
  if h : i < opts.size then
    let c := opts[i]
    if faceBounds.size ≤ c.ordFaceIdx || bndOrdBounds.size ≤ c.ordBndIdx ||
       faceBounds.size ≤ c.cutFaceIdx || bndCutBounds.size ≤ c.cutBndIdx then none
    else
      let delta := (faceBounds.getD c.cutFaceIdx 0 + bndCutBounds.getD c.cutBndIdx 0) -
                   (faceBounds.getD c.ordFaceIdx 0 + bndOrdBounds.getD c.ordBndIdx 0)
      maxCutUpgradeAux faceBounds bndOrdBounds bndCutBounds opts (i + 1) (max best delta)
  else some best
termination_by opts.size - i

def maxCutUpgrade (faceBounds bndOrdBounds bndCutBounds : Array Int)
    (opts : Array D2CutOption) : Option Int :=
  if h : 0 < opts.size then
    let c := opts[0]
    if faceBounds.size ≤ c.ordFaceIdx || bndOrdBounds.size ≤ c.ordBndIdx ||
       faceBounds.size ≤ c.cutFaceIdx || bndCutBounds.size ≤ c.cutBndIdx then none
    else
      let delta := (faceBounds.getD c.cutFaceIdx 0 + bndCutBounds.getD c.cutBndIdx 0) -
                   (faceBounds.getD c.ordFaceIdx 0 + bndOrdBounds.getD c.ordBndIdx 0)
      maxCutUpgradeAux faceBounds bndOrdBounds bndCutBounds opts 1 delta
  else none

def evalD2TransWeight (cert : D2BundleCert) (tr : D2SectorTrans) : Option (Int × Option Int) :=
  match sumBoundIdxsArr cert.faceBounds tr.faceIdxs,
        sumBoundIdxsArr cert.bndOrdBounds tr.bndIdxs with
  | some fSum, some bSum =>
    let ang : Int := if tr.piAngleNum == 0 then 0 else upperPiRat tr.piAngleNum cert.den
    let w0 := fSum + bSum + ang
    if cert.e1Flag && !tr.cutOpts.isEmpty then
      match maxCutUpgrade cert.faceBounds cert.bndOrdBounds cert.bndCutBounds tr.cutOpts with
      | none => none
      | some upg => some (w0, some (w0 + upg))
    else
      some (w0, none)
  | _, _ => none

def evalD2FanWeight (cert : D2BundleCert) (fan : D2EndpointFan) : Option (Int × Option Int) :=
  match sumBoundIdxsArr cert.faceBounds fan.faceIdxs,
        sumBoundIdxsArr cert.bndOrdBounds fan.bndIdxs with
  | some fSum, some bSum =>
    let v0 := fSum + bSum
    if cert.e1Flag && !fan.cutOpts.isEmpty then
      match maxCutUpgrade cert.faceBounds cert.bndOrdBounds cert.bndCutBounds fan.cutOpts with
      | none => none
      | some upg => some (v0, some (v0 + upg))
    else
      some (v0, none)
  | _, _ => none

@[inline] def optMax (cur : Option Int) (cand : Int) : Option Int :=
  match cur with
  | none => some cand
  | some v => some (max v cand)

def relaxD2Trans (cert : D2BundleCert) (st : Array (Option Int) × Array (Option Int))
    (tr : D2SectorTrans) : Option (Array (Option Int) × Array (Option Int)) :=
  let (dp0, dp1) := st
  if dp0.size ≤ tr.src || dp0.size ≤ tr.dst || tr.dst ≤ tr.src then none
  else
    match evalD2TransWeight cert tr with
    | none => none
    | some (w0, optW1) =>
      let dp0' :=
        match dp0.getD tr.src none with
        | none => dp0
        | some prev0 => dp0.set! tr.dst (optMax (dp0.getD tr.dst none) (prev0 + w0))
      let dp1a :=
        match dp1.getD tr.src none with
        | none => dp1
        | some prev1 => dp1.set! tr.dst (optMax (dp1.getD tr.dst none) (prev1 + w0))
      let dp1' :=
        match cert.e1Flag, optW1, dp0.getD tr.src none with
        | true, some w1, some prev0 =>
          dp1a.set! tr.dst (optMax (dp1a.getD tr.dst none) (prev0 + w1))
        | _, _, _ => dp1a
      some (dp0', dp1')

def runD2SectorDPAux (cert : D2BundleCert) (trans : Array D2SectorTrans) (i : Nat)
    (st : Array (Option Int) × Array (Option Int)) :
    Option (Array (Option Int) × Array (Option Int)) :=
  if h : i < trans.size then
    match relaxD2Trans cert st trans[i] with
    | none => none
    | some st' => runD2SectorDPAux cert trans (i + 1) st'
  else some st
termination_by trans.size - i

def runD2SectorDP (cert : D2BundleCert) (nNodes : Nat) (trans : Array D2SectorTrans) :
    Option (Array (Option Int) × Array (Option Int)) :=
  if nNodes == 0 then none
  else
    let init0 := (Array.replicate nNodes none).set! 0 (some 0)
    let init1 := Array.replicate nNodes none
    runD2SectorDPAux cert trans 0 (init0, init1)

def blockEarDelta : D2BlockKind → Nat
  | .c2 => 0
  | .c4 => 1
  | .c6 _ => 2

def checkD2SectorConservation (allowC4 allowC6 : Bool) (fluxDim : Nat)
    (nodes : Array D2NodeFlux) (trans : Array D2SectorTrans) : Bool :=
  0 < nodes.size &&
  vecEq (nodes.getD 0 ⟨0, false, #[]⟩).fluxVec (vecZero fluxDim) &&
  (nodes.getD 0 ⟨0, false, #[]⟩).eCur == 0 &&
  allArray nodes (fun nd => nd.fluxVec.size == fluxDim) &&
  allArray trans fun tr =>
    tr.src < tr.dst && tr.dst < nodes.size &&
    tr.fluxDelta.size == fluxDim &&
    (match tr.blockKind with
     | .c2 => true
     | .c4 => allowC4
     | .c6 _ => allowC6) &&
    (let nSrc := nodes.getD tr.src ⟨0, false, #[]⟩
     let nDst := nodes.getD tr.dst ⟨0, false, #[]⟩
     nDst.eCur == nSrc.eCur + blockEarDelta tr.blockKind &&
     vecEq (vecAdd nSrc.fluxVec tr.fluxDelta) nDst.fluxVec)

def checkD2BucketDP (cert : D2BundleCert) (bktDP : D2BucketDP) : Bool :=
  let fluxDim := bktDP.baseFlux.size
  bktDP.tableEntryId < cert.tableEntries.size &&
  checkD2SectorConservation cert.allowC4 cert.allowC6 fluxDim bktDP.sec0Nodes bktDP.sec0Trans &&
  checkD2SectorConservation cert.allowC4 cert.allowC6 fluxDim bktDP.sec1Nodes bktDP.sec1Trans &&
  allArray bktDP.fansX (fun f => f.fluxDelta.size == fluxDim) &&
  allArray bktDP.fansY (fun f => f.fluxDelta.size == fluxDim) &&
  match sumBoundIdxsArr cert.faceBounds bktDP.baseFaceIdxs,
        runD2SectorDP cert bktDP.sec0Nodes.size bktDP.sec0Trans,
        runD2SectorDP cert bktDP.sec1Nodes.size bktDP.sec1Trans with
  | some baseF, some (dp0_0, dp0_1), some (dp1_0, dp1_1) =>
    let baseAng := if bktDP.basePiAngleNum == 0 then 0
                   else upperPiRat bktDP.basePiAngleNum cert.den
    let baseB := baseF + baseAng + bktDP.baseB0Raw
    let hasH3 := 3 ≤ cert.gMinMax
    allArray bktDP.joins fun jn =>
      jn.end0 < bktDP.sec0Nodes.size &&
      jn.end1 < bktDP.sec1Nodes.size &&
      jn.fanXIdx < bktDP.fansX.size &&
      jn.fanYIdx < bktDP.fansY.size &&
      (let n0 := bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩
       let n1 := bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩
       let fX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
       let fY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
       let totFlux := vecAdd (vecAdd (vecAdd (vecAdd bktDP.baseFlux n0.fluxVec) n1.fluxVec)
                        fX.fluxDelta) fY.fluxDelta
       let joinActive :=
         n0.eCur + n1.eCur == bktDP.eTot &&
         (!hasH3 || bktDP.portGe3 || n0.hasH3 || n1.hasH3)
       vecEq totFlux (vecZero fluxDim) &&
       if !joinActive then true
       else
         match evalD2FanWeight cert fX, evalD2FanWeight cert fY with
         | some (vx0, optVx1), some (vy0, optVy1) =>
           let checkOpt (ov0 ov1 : Option Int) (vx vy : Int) : Bool :=
             match ov0, ov1 with
             | some v0, some v1 => baseB + v0 + v1 + vx + vy < 0
             | _, _ => true
           if !cert.e1Flag then
             checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy0
           else
             checkOpt (dp0_1.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy0 &&
             checkOpt (dp0_0.getD jn.end0 none) (dp1_1.getD jn.end1 none) vx0 vy0 &&
             (match optVx1 with
              | none => true
              | some vx1 => checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx1 vy0) &&
             (match optVy1 with
              | none => true
              | some vy1 => checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy1)
         | _, _ => false)
  | _, _, _ => false

/-- Complete two-sector DP bundle verifier (`z_mode = 1` ONLY; exact mirror of
`TwoDeepSectorDP.checkD2Bundle`). -/
@[noinline] def checkD2Bundle (cert : D2BundleCert) : Bool :=
  0 < cert.den &&
  0 < cert.eqDen &&
  cert.B + cert.K + 2 == cert.nTarget &&
  validD2Flags cert.flags &&
  (let B0 := cert.B - (if cert.e1Flag then 1 else 0)
   let activeBkts := cert.bucketDPs.map (fun b => b.bucket)
   allArray cert.eq8Rows (checkD2Eq8Row B0 cert.eqDen) &&
   allArray cert.gamEntries (checkD2GamEntry activeBkts cert.eq8Rows) &&
   allArray cert.tableEntries (fun te => (materializeD2Table cert.motherTables te).isSome) &&
   allArray cert.bucketDPs (checkD2BucketDP cert))

@[noinline] def checkD2BucketComplement (expectedBkts : List D2Bucket) (cert : D2BundleCert) : Bool :=
  let active := cert.bucketDPs.toList.map (fun b => b.bucket)
  expectedBkts.all fun b => active.contains b || cert.exclBkts.contains b

@[noinline] def checkD2BundlePartition (expectedBkts : List D2Bucket) (bundles : List D2BundleCert) : Bool :=
  expectedBkts.all fun b =>
    bundles.any fun cert => (cert.bucketDPs.toList.map (fun x => x.bucket)).contains b

/-! ### Pure `z_mode = 1` Canonical Bucket Enumerator -/

def eFeasibleOnSector (e a : Nat) (allowC4 allowC6 : Bool) : Bool :=
  let maxN6 := if allowC6 then e / 2 else 0
  anyIdx (maxN6 + 1) fun n6 =>
    let rem := e - 2 * n6
    (rem == 0 || allowC4) && n6 + rem ≤ a

def bucketFeasibleE (a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) : Bool :=
  anyIdx (eTot + 1) fun e0 =>
    let e1v := eTot - e0
    eFeasibleOnSector e0 a0 allowC4 allowC6 &&
    eFeasibleOnSector e1v a1 allowC4 allowC6 &&
    (let hi0 := (a0 - 1) * gMaxCore + e0 * gMaxTip
     let hi1 := (a1 - 1) * gMaxCore + e1v * gMaxTip
     L0 ≤ hi0 && L1 ≤ hi1 &&
     (gMinMax == 0 || gX ≥ gMinMax || gY ≥ gMinMax ||
      (a0 ≥ 2 && L0 ≥ gMinMax && gMaxCore ≥ gMinMax) ||
      (a1 ≥ 2 && L1 ≥ gMinMax && gMaxCore ≥ gMinMax) ||
      (e0 ≥ 1 && L0 ≥ gMinMax && gMaxTip ≥ gMinMax) ||
      (e1v ≥ 1 && L1 ≥ gMinMax && gMaxTip ≥ gMinMax)))

def enumL0Loop (a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (L0 : Nat) (acc : Array D2Bucket) : Array D2Bucket :=
  if L0 ≤ rem then
    let L1 := rem - L0
    let acc' :=
      if a0 == a1 && gX == gY && L0 > L1 then acc
      else if bucketFeasibleE a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 then
        acc.push ⟨a0, a1, L0, L1, gX, gY⟩
      else acc
    enumL0Loop a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (L0 + 1) acc'
  else acc
termination_by rem + 1 - L0

def enumGYLoop (a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (gY : Nat) (acc : Array D2Bucket) : Array D2Bucket :=
  if gY ≤ gMaxCore then
    let acc' :=
      if (gX > gY && a0 == a1) || gX + gY > B0 then acc
      else enumL0Loop a0 a1 gX gY (B0 - gX - gY) eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 0 acc
    enumGYLoop a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (gY + 1) acc'
  else acc
termination_by gMaxCore + 1 - gY

def enumGXLoop (a0 a1 B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (gX : Nat) (acc : Array D2Bucket) : Array D2Bucket :=
  if gX ≤ gMaxCore then
    let acc' := enumGYLoop a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 0 acc
    enumGXLoop a0 a1 B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (gX + 1) acc'
  else acc
termination_by gMaxCore + 1 - gX

def enumAPairsLoop (aPairs : Array (Nat × Nat)) (B0 kTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (i : Nat) (acc : Array D2Bucket) : Option (Array D2Bucket) :=
  if h : i < aPairs.size then
    let (a0, a1) := aPairs[i]
    if kTot < a0 + a1 then none
    else
      let acc' := enumGXLoop a0 a1 B0 (kTot - a0 - a1) gMaxCore gMaxTip gMinMax allowC4 allowC6 0 acc
      enumAPairsLoop aPairs B0 kTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (i + 1) acc'
  else some acc
termination_by aPairs.size - i

/-- Exact `z_mode = 1` canonical bucket enumeration (`zMode != 1` is rejected). -/
@[noinline] def enumerateD2Buckets (aPairs : Array (Nat × Nat)) (N B : Nat)
    (gMaxCore gMaxTip gMinMax : Nat) (allowC4 allowC6 : Bool) (e1Flag zMode : Nat) :
    Option (Array D2Bucket) :=
  if zMode != 1 || e1Flag > 1 || B < e1Flag || N < B + 2 then none
  else enumAPairsLoop aPairs (B - e1Flag) (N - B - 2) gMaxCore gMaxTip gMinMax allowC4 allowC6 0 #[]

/-! ### Decoded `Array Int` Parser for `D2BundleCert` -/

def decodeD2Bucket (data : Array Int) (pos : Nat) : Option (D2Bucket × Nat) := do
  let (a0, p) ← readNat data pos
  let (a1, p) ← readNat data p
  let (L0, p) ← readNat data p
  let (L1, p) ← readNat data p
  let (gX, p) ← readNat data p
  let (gY, p) ← readNat data p
  some ({ a0, a1, L0, L1, gX, gY }, p)

def decodeD2Eq8Row (data : Array Int) (pos : Nat) : Option (D2Eq8Row × Nat) := do
  let (k, p) ← readNat data pos
  let (aNum, p) ← readInt data p
  let (b0Num, p) ← readInt data p
  let (cNum, p) ← readInt data p
  let (dLoRaw, p) ← readInt data p
  let (dHiRaw, p) ← readInt data p
  let (depth, p) ← readNat data p
  some ({ k, aNum, b0Num, cNum, dLoRaw, dHiRaw, depth }, p)

def decodeD2GamEntry (data : Array Int) (pos : Nat) : Option (D2GamEntry × Nat) := do
  let (bktIdx, p) ← readNat data pos
  let (uX, p) ← readNat data p
  let (uY, p) ← readNat data p
  let (side, p) ← readNat data p
  let (k, p) ← readNat data p
  let (wa100, p) ← readNat data p
  let (wb100, p) ← readNat data p
  let (wc100, p) ← readNat data p
  let (wd100, p) ← readNat data p
  let (gInt, p) ← readInt data p
  some ({ bktIdx, uX, uY, side, k, wa100, wb100, wc100, wd100, gInt }, p)

def decodeD2TableEntry (data : Array Int) (pos : Nat) : Option (D2TableEntry × Nat) := do
  let (motherId, p) ← readNat data pos
  let (delta, p) ← readList readNatIntPair data p
  some ({ motherId, delta }, p)

def decodeD2BlockKind (data : Array Int) (pos : Nat) : Option (D2BlockKind × Nat) :=
  match readNat data pos with
  | some (0, p) => some (.c2, p)
  | some (1, p) => some (.c4, p)
  | some (2, p) => some (.c6 false, p)
  | some (3, p) => some (.c6 true, p)
  | _ => none

def decodeD2NodeFlux (data : Array Int) (pos : Nat) : Option (D2NodeFlux × Nat) := do
  let (eCur, p) ← readNat data pos
  let (hasH3, p) ← readBool data p
  let (fluxVec, p) ← readIntArray data p
  some ({ eCur, hasH3, fluxVec }, p)

def decodeD2CutOption (data : Array Int) (pos : Nat) : Option (D2CutOption × Nat) := do
  let (ordFaceIdx, p) ← readNat data pos
  let (ordBndIdx, p) ← readNat data p
  let (cutFaceIdx, p) ← readNat data p
  let (cutBndIdx, p) ← readNat data p
  some ({ ordFaceIdx, ordBndIdx, cutFaceIdx, cutBndIdx }, p)

def decodeD2SectorTrans (data : Array Int) (pos : Nat) : Option (D2SectorTrans × Nat) := do
  let (src, p) ← readNat data pos
  let (dst, p) ← readNat data p
  let (blockKind, p) ← decodeD2BlockKind data p
  let (faceIdxs, p) ← readNatArray data p
  let (bndIdxs, p) ← readNatArray data p
  let (cutOpts, p) ← readArray decodeD2CutOption data p
  let (piAngleNum, p) ← readInt data p
  let (fluxDelta, p) ← readIntArray data p
  some ({ src, dst, blockKind, faceIdxs, bndIdxs, cutOpts, piAngleNum, fluxDelta }, p)

def decodeD2EndpointFan (data : Array Int) (pos : Nat) : Option (D2EndpointFan × Nat) := do
  let (faceIdxs, p) ← readNatArray data pos
  let (bndIdxs, p) ← readNatArray data p
  let (cutOpts, p) ← readArray decodeD2CutOption data p
  let (fluxDelta, p) ← readIntArray data p
  some ({ faceIdxs, bndIdxs, cutOpts, fluxDelta }, p)

def decodeD2JoinSpec (data : Array Int) (pos : Nat) : Option (D2JoinSpec × Nat) := do
  let (end0, p) ← readNat data pos
  let (end1, p) ← readNat data p
  let (fanXIdx, p) ← readNat data p
  let (fanYIdx, p) ← readNat data p
  some ({ end0, end1, fanXIdx, fanYIdx }, p)

def decodeD2BucketDP (data : Array Int) (pos : Nat) : Option (D2BucketDP × Nat) := do
  let (bucket, p) ← decodeD2Bucket data pos
  let (eTot, p) ← readNat data p
  let (portGe3, p) ← readBool data p
  let (tableEntryId, p) ← readNat data p
  let (baseFaceIdxs, p) ← readNatArray data p
  let (basePiAngleNum, p) ← readInt data p
  let (baseB0Raw, p) ← readInt data p
  let (baseFlux, p) ← readIntArray data p
  let (sec0Nodes, p) ← readArray decodeD2NodeFlux data p
  let (sec0Trans, p) ← readArray decodeD2SectorTrans data p
  let (sec1Nodes, p) ← readArray decodeD2NodeFlux data p
  let (sec1Trans, p) ← readArray decodeD2SectorTrans data p
  let (fansX, p) ← readArray decodeD2EndpointFan data p
  let (fansY, p) ← readArray decodeD2EndpointFan data p
  let (joins, p) ← readArray decodeD2JoinSpec data p
  some ({
    bucket, eTot, portGe3, tableEntryId, baseFaceIdxs, basePiAngleNum, baseB0Raw,
    baseFlux, sec0Nodes, sec0Trans, sec1Nodes, sec1Trans, fansX, fansY, joins
  }, p)

def decodeD2BundleCert (data : Array Int) : Option D2BundleCert := do
  let (nTarget, p) ← readNat data 0
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (den, p) ← readInt data p
  let (eqDen, p) ← readInt data p
  let (gMaxCore, p) ← readNat data p
  let (gMaxTip, p) ← readNat data p
  let (gMinMax, p) ← readNat data p
  let (allowC4, p) ← readBool data p
  let (allowC6, p) ← readBool data p
  let (e1Flag, p) ← readBool data p
  let (flags, p) ← readNat data p
  let (exclBkts, p) ← readList decodeD2Bucket data p
  let (eq8Rows, p) ← readArray decodeD2Eq8Row data p
  let (gamEntries, p) ← readArray decodeD2GamEntry data p
  let (motherTables, p) ← readArray readIntArray data p
  let (tableEntries, p) ← readArray decodeD2TableEntry data p
  let (faceBounds, p) ← readIntArray data p
  let (bndOrdBounds, p) ← readIntArray data p
  let (bndCutBounds, p) ← readIntArray data p
  let (bucketDPs, p) ← readArray decodeD2BucketDP data p
  if p == data.size then
    some {
      nTarget, B, K, den, eqDen, gMaxCore, gMaxTip, gMinMax, allowC4, allowC6,
      e1Flag, flags, exclBkts, eq8Rows, gamEntries, motherTables, tableEntries,
      faceBounds, bndOrdBounds, bndCutBounds, bucketDPs
    }
  else none

/-- Direct decoded-`Array Int` checker for a 2-deep sector DP bundle. -/
@[noinline] def checkD2BundleFromArray (data : Array Int) : Bool :=
  match decodeD2BundleCert data with
  | none => false
  | some cert => checkD2Bundle cert

/-- Typed pure-`Init` decoder & validator for compact `SectorDP` streams:
    validates `validD2Flags`, `enumerateD2Buckets`, bucket complement, `checkD2Eq8Row`
    at exact `S = 2^64`, `checkD2GamEntry`, and 8-slot `applySparseDelta`. -/
def decodeK302MotherAux (data : Array Int) : Nat → Nat → Array (Array (Array Int)) → Option (Array (Array (Array Int)) × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc => do
    let (slots, p1) ← readArrayAux readIntArray data 8 pos (Array.emptyWithCapacity 8)
    decodeK302MotherAux data rem p1 (acc.push slots)

def checkK302SlotsAux (data : Array Int) (ms : Array (Array Int)) : Nat → Nat → Nat → Option Nat
  | 0, _, pos => some pos
  | rem + 1, s, pos => do
    let (dl, p1) ← readList readNatIntPair data pos
    match VoronoiK3.applySparseDelta (ms.getD s #[]) dl with
    | none => none
    | some _ => checkK302SlotsAux data ms rem (s + 1) p1

def checkK302TableEntriesAux (data : Array Int) (mothers : Array (Array (Array Int))) :
    Nat → Nat → Nat → Option (Nat × Nat)
  | 0, pos, okCnt => some (okCnt, pos)
  | rem + 1, pos, okCnt => do
    let (mid, p1) ← readNat data pos
    if mothers.size ≤ mid then none
    else
      let p2 ← checkK302SlotsAux data (mothers.getD mid #[]) 8 0 p1
      checkK302TableEntriesAux data mothers rem p2 (okCnt + 1)

structure K302Hdr where
  tag : Nat
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  gmc : Nat
  gmt : Nat
  gmm : Nat
  ac4 : Bool
  ac6 : Bool
  e1f : Nat
  zm : Nat
  flags : Nat
  eqDen : Int
  deriving Inhabited

def decodeK302Hdr (data : Array Int) : Option (K302Hdr × Nat) := do
  let (tag, p) ← readNat data 0
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (gmc, p) ← readNat data p
  let (gmt, p) ← readNat data p
  let (gmm, p) ← readNat data p
  let (ac4, p) ← readBool data p
  let (ac6, p) ← readBool data p
  let (e1f, p) ← readNat data p
  let (zm, p) ← readNat data p
  let (flags, p) ← readNat data p
  let (eqDen, p) ← readInt data p
  some ({ tag, nTarget, B, K, d, gmc, gmt, gmm, ac4, ac6, e1f, zm, flags, eqDen }, p)

@[noinline] def checkK302TypedStreamFromArray (data : Array Int) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let (hd, p) ← decodeK302Hdr data
  if hd.tag != 302 || hd.B + hd.K + hd.d != hd.nTarget || hd.d != 2 || hd.zm != 1 || !validD2Flags hd.flags then none
  else
    let B0 := hd.B - hd.e1f
    let (aPairs, p) ← readArray readNatPair data p
    match enumerateD2Buckets aPairs hd.nTarget hd.B hd.gmc hd.gmt hd.gmm hd.ac4 hd.ac6 hd.e1f hd.zm with
    | none => none
    | some enumB =>
      let (activeBkts, p) ← readArray decodeD2Bucket data p
      let (exclBkts, p) ← readList decodeD2Bucket data p
      let (eq8Rows, p) ← readArray decodeD2Eq8Row data p
      let (gamEntries, p) ← readArray decodeD2GamEntry data p
      let (nM, p) ← readNat data p
      let (mothers, p) ← decodeK302MotherAux data nM p (Array.emptyWithCapacity nM)
      let (nT, p) ← readNat data p
      let (okT, p) ← checkK302TableEntriesAux data mothers nT p 0
      if p != data.size then none
      else
        let okEnum := allArray enumB fun b => activeBkts.contains b || exclBkts.contains b
        let okEq8 := allArray eq8Rows (checkD2Eq8Row B0 hd.eqDen)
        let okGam := allArray gamEntries (checkD2GamEntry activeBkts eq8Rows)
        if okEnum && okEq8 && okGam then
          some (enumB.size, eq8Rows.size, gamEntries.size, nM, okT)
        else none


/-! ### Complete Online-K2 Two-Sector DP Decoder, Universe Builder, Conservation Audit & `checkD2BucketDP` Driver -/

open VoronoiK2

/-- Flat role-key matching exact canonical tuple sort order for two-sector DP:
    `0="D", 1="O3", 2="O4", 3="O5", 4="OX", 5="OX_L", 6="OX_R",
     7="OY", 8="OY_L", 9="OY_R", 10="S", 11="SX", 12="SY", 13="St"`. -/
structure V302 where
  tag : Nat
  a : List Int
  deriving DecidableEq, Inhabited

def V302.cmp (u v : V302) : Ordering :=
  match compare u.tag v.tag with
  | .eq => VoronoiK3.cmpIntList u.a v.a
  | o => o

instance : Ord V302 := ⟨V302.cmp⟩

def hashV302 (h : UInt64) (v : V302) : UInt64 :=
  v.a.foldl hashInt64Mix (hashInt64Mix h (Int.ofNat v.tag))

instance : K2Key V302 where
  hashK v := hashV302 14695981039346656037 v
  beqK a b := a == b

/-- Edge role-key matching exact canonical tuple sort order for two-sector DP:
    `tag: 0="OO", 1="OO_CUT", 2="SD", 3="SO", 4="SO_Z"`
    `sub: for SD: 0="SD_0", 1="SD_L", 2="SD_R"; for SO: 0="SO_L", 1="SO_R", 2="SO_in"`. -/
structure E302 where
  tag : Nat
  sub : Nat
  v0 : V302
  v1 : V302
  deriving DecidableEq, Inhabited

def E302.cmp (x y : E302) : Ordering :=
  match compare x.tag y.tag with
  | .eq =>
    match compare x.sub y.sub, V302.cmp x.v0 y.v0 with
    | .eq, .eq => V302.cmp x.v1 y.v1
    | .eq, o => o
    | o, _ => o
  | o => o

instance : Ord E302 := ⟨E302.cmp⟩

instance : K2Key E302 where
  hashK e :=
    let h := hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat e.tag)) (Int.ofNat e.sub)
    hashV302 (hashV302 h e.v0) e.v1
  beqK a b := a == b

/-- IE key matching exact canonical tuple sort order for two-sector DP:
    `tag: 0="C2", 1="C4_2", 2="C4_L", 3="C4_R", 4="C6",
          5="C6_12", 6="C6_1A", 7="C6_AB", 8="C6_B2", 9="C6_dg0", 10="C6_dg1"`
    `suf (C6 only): 0="12", 1="1A", 2="AB", 3="B2", 4="dg"`. -/
structure IE302 where
  tag : Nat
  isSec : Bool
  sjt : Int
  vs : List V302
  gs : List Int
  diag : Int
  suf : Nat
  deriving DecidableEq, Inhabited

def cmpV302List : List V302 → List V302 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match V302.cmp x y with
    | .eq => cmpV302List xs ys
    | o => o

def IE302.cmp (x y : IE302) : Ordering :=
  match compare x.tag y.tag with
  | .eq =>
    if x.isSec then
      match compare x.sjt y.sjt, cmpV302List x.vs y.vs with
      | .eq, .eq =>
        match compare x.diag y.diag with
        | .eq => compare x.suf y.suf
        | o => o
      | .eq, o => o
      | o, _ => o
    else
      match VoronoiK3.cmpIntList x.gs y.gs with
      | .eq =>
        match compare x.diag y.diag with
        | .eq => compare x.suf y.suf
        | o => o
      | o => o
  | o => o

instance : Ord IE302 := ⟨IE302.cmp⟩

instance : K2Key IE302 where
  hashK k :=
    let h := hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat k.tag)) (if k.isSec then 1 else 0)
    let h := hashInt64Mix h k.sjt
    let h := k.vs.foldl hashV302 h
    let h := k.gs.foldl hashInt64Mix h
    hashInt64Mix (hashInt64Mix h k.diag) (Int.ofNat k.suf)
  beqK a b := a == b

structure Corner302 where
  v : V302
  ek : Option E302
  sgn : Int
  ie : Option Nat
  ies : Int
  deriving DecidableEq, Inhabited

def cmpOptE302 : Option E302 → Option E302 → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => E302.cmp a b

def Corner302.cmp (a b : Corner302) : Ordering :=
  match V302.cmp a.v b.v, cmpOptE302 a.ek b.ek, compare a.sgn b.sgn with
  | .eq, .eq, .eq =>
    let ai : Int := match a.ie with | none => -1 | some k => Int.ofNat k
    let bi : Int := match b.ie with | none => -1 | some k => Int.ofNat k
    match compare ai bi with
    | .eq => compare a.ies b.ies
    | o => o
  | .eq, .eq, o => o
  | .eq, o, _ => o
  | o, _, _ => o

structure FSpecKey302 where
  ft : Nat    -- 0=DSS, 1=SDD, 2=SOO, 3=SSO, 4=SSS
  c0 : Corner302
  c1 : Corner302
  c2 : Corner302
  gl : Array (Nat × Nat × Rat)  -- (slot, gi, coeff)
  deriving DecidableEq, Inhabited

def hashCorner302 (h : UInt64) (c : Corner302) : UInt64 :=
  let h := hashV302 h c.v
  let h := match c.ek with
    | none => mix64 h
    | some e => hashInt64Mix (hashV302 (hashV302 (hashInt64Mix h (Int.ofNat e.tag)) e.v0) e.v1) (Int.ofNat e.sub)
  let ieI : Int := match c.ie with | none => -1 | some k => Int.ofNat k
  hashInt64Mix (hashInt64Mix (hashInt64Mix h c.sgn) ieI) c.ies

instance : K2Key FSpecKey302 where
  hashK f :=
    let h := hashCorner302 (hashCorner302 (hashCorner302 (hashInt64Mix 14695981039346656037 (Int.ofNat f.ft)) f.c0) f.c1) f.c2
    f.gl.foldl (fun a (sl, gi, cf) => hashRatMix (hashInt64Mix (hashInt64Mix a (Int.ofNat sl)) (Int.ofNat gi)) cf) h
  beqK a b := a == b

structure BSpecKey302 where
  ou : V302
  ov : V302
  ekOO : E302
  gL : Array (Nat × Rat)
  gf1i : Array (Nat × Rat)
  gf1j : Array (Nat × Rat)
  isCut : Bool
  deriving DecidableEq, Inhabited

instance : K2Key BSpecKey302 where
  hashK b :=
    let h := hashV302 (hashV302 14695981039346656037 b.ou) b.ov
    let h := hashInt64Mix (hashV302 (hashV302 (hashInt64Mix h (Int.ofNat b.ekOO.tag)) b.ekOO.v0) b.ekOO.v1) (Int.ofNat b.ekOO.sub)
    let h := b.gL.foldl (fun a (gi, cf) => hashRatMix (hashInt64Mix a (Int.ofNat gi)) cf) h
    let h := b.gf1i.foldl (fun a (gi, cf) => hashRatMix (hashInt64Mix a (Int.ofNat gi)) cf) h
    let h := b.gf1j.foldl (fun a (gi, cf) => hashRatMix (hashInt64Mix a (Int.ofNat gi)) cf) h
    mix64 (h ^^^ (if b.isCut then 1 else 0))
  beqK a b := a == b

/-- Full lossless two-sector DP payload structures. -/
structure K302FullMother where
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  f1 : Array Int
  f2 : Array Int
  ilx : Array Int
  ile : Array Int
  ilam : Array Int
  deriving Inhabited

structure K302FullTE where
  mid : Nat
  dL : Int
  dp : List (Nat × Int)
  dlx : List (Nat × Int)
  dle : List (Nat × Int)
  df1 : List (Nat × Int)
  df2 : List (Nat × Int)
  dilx : List (Nat × Int)
  dile : List (Nat × Int)
  dilam : List (Nat × Int)
  deriving Inhabited

structure K302FullHdr where
  tag : Nat
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  uNum : Int
  uDen : Int
  den : Int
  eqDen : Int
  gmc : Nat
  gmt : Nat
  gmm : Nat
  ac4 : Bool
  ac6 : Bool
  e1f : Nat
  zm : Nat
  fc200 : Bool
  flags : Nat
  deriving Inhabited

structure K302FullCert where
  hd : K302FullHdr
  aPairs : Array (Nat × Nat)
  activeBkts : Array D2Bucket
  exclBkts : List D2Bucket
  eq8Rows : Array D2Eq8Row
  gamEntries : Array D2GamEntry
  mothers : Array K302FullMother
  tEnts : Array K302FullTE
  bktTid : Array Nat
  deriving Inhabited

def decodeK302FullHdr (data : Array Int) : Option (K302FullHdr × Nat) := do
  let (tag, p) ← readNat data 0
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (uNum, p) ← readInt data p
  let (uDen, p) ← readInt data p
  let (den, p) ← readInt data p
  let (eqDen, p) ← readInt data p
  let (gmc, p) ← readNat data p
  let (gmt, p) ← readNat data p
  let (gmm, p) ← readNat data p
  let (ac4, p) ← readBool data p
  let (ac6, p) ← readBool data p
  let (e1f, p) ← readNat data p
  let (zm, p) ← readNat data p
  let (fc200, p) ← readBool data p
  let (flags, p) ← readNat data p
  some ({ tag, nTarget, B, K, d, uNum, uDen, den, eqDen, gmc, gmt, gmm, ac4, ac6, e1f, zm, fc200, flags }, p)

def decodeK302FullMother (data : Array Int) (pos : Nat) : Option (K302FullMother × Nat) := do
  let (L, p) ← readInt data pos
  let (pv, p) ← readIntArray data p
  let (lx, p) ← readIntArray data p
  let (le, p) ← readIntArray data p
  let (f1, p) ← readIntArray data p
  let (f2, p) ← readIntArray data p
  let (ilx, p) ← readIntArray data p
  let (ile, p) ← readIntArray data p
  let (ilam, p) ← readIntArray data p
  some ({ L, p := pv, lx, le, f1, f2, ilx, ile, ilam }, p)

def decodeK302FullTE (data : Array Int) (pos : Nat) : Option (K302FullTE × Nat) := do
  let (mid, p) ← readNat data pos
  let (dL, p) ← readInt data p
  let (dp, p) ← readList readNatIntPair data p
  let (dlx, p) ← readList readNatIntPair data p
  let (dle, p) ← readList readNatIntPair data p
  let (df1, p) ← readList readNatIntPair data p
  let (df2, p) ← readList readNatIntPair data p
  let (dilx, p) ← readList readNatIntPair data p
  let (dile, p) ← readList readNatIntPair data p
  let (dilam, p) ← readList readNatIntPair data p
  some ({ mid, dL, dp, dlx, dle, df1, df2, dilx, dile, dilam }, p)

def decodeK302FullCert (data : Array Int) : Option K302FullCert := do
  let (hd, p) ← decodeK302FullHdr data
  if hd.tag != 302 then none
  else
    let (aPairs, p) ← readArray readNatPair data p
    let (activeBkts, p) ← readArray decodeD2Bucket data p
    let (exclBkts, p) ← readList decodeD2Bucket data p
    let (eq8Rows, p) ← readArray decodeD2Eq8Row data p
    let (gamEntries, p) ← readArray decodeD2GamEntry data p
    let (mothers, p) ← readArray decodeK302FullMother data p
    let (tEnts, p) ← readArray decodeK302FullTE data p
    let (bktTid, p) ← readNatArray data p
    if p == data.size then
      some { hd, aPairs, activeBkts, exclBkts, eq8Rows, gamEntries, mothers, tEnts, bktTid }
    else none

/-! #### Fast Exact Integer-Interned `D2` Universe Builder -/

structure GamMeta302 where
  bi : Nat
  uX : Nat
  uY : Nat
  side : Nat
  k : Nat
  Ak : Rat
  B0k : Rat
  ck : Rat
  wa : Rat
  wb : Rat
  wc : Rat
  wd : Rat
  gInt : Int
  deriving Inhabited

/-- Sector DP node key: `ROOT` (`kind = 0`) | inner (`kind = 1`) | `END` (`kind = 2`). -/
structure Sig302 where
  xb : Nat
  g : Nat
  tp : Nat
  sjt : Nat
  pt : Nat
  deriving DecidableEq, Inhabited

/-- Interned `V302` wrapper so `D2NdKey2` carries exact `prevOId: Nat` (0 = none) with zero ambiguity. -/
structure D2NdKey2 where
  stepT : Nat
  kind : Nat
  lCur : Nat
  eCur : Nat
  sig : Sig302
  prevOId : Nat
  prevG : Nat
  foG : Nat
  foT : Nat
  oLeftG : Nat
  oLeftT : Nat
  h3 : Bool
  deriving DecidableEq, Inhabited

instance : K2Key D2NdKey2 where
  hashK k :=
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix 14695981039346656037 (Int.ofNat k.stepT)) (Int.ofNat k.kind)) (Int.ofNat k.lCur)
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.eCur)) (Int.ofNat k.sig.xb)) (Int.ofNat k.sig.g)
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.sig.tp)) (Int.ofNat k.sig.sjt)) (Int.ofNat k.sig.pt)
    let h := hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.prevOId)) (Int.ofNat k.prevG)) (Int.ofNat k.foG)
    mix64 (hashInt64Mix (hashInt64Mix (hashInt64Mix h (Int.ofNat k.foT)) (Int.ofNat k.oLeftG)) (Int.ofNat k.oLeftT) ^^^ (if k.h3 then 1 else 0))
  beqK a b := a == b

structure D2RawTrans where
  src : Nat
  dst : Nat
  bk : D2BlockKind
  fs : Array Nat
  bs : Array Nat
  cs : Array D2CutOption
  ies : Array Nat
  svsP : Array V302
  de : Nat
  deriving Inhabited

structure D2RawFan where
  fs : Array Nat
  bs : Array Nat
  cs : Array D2CutOption
  deriving Inhabited

structure D2BuiltBkt where
  bi : Nat
  bkt : D2Bucket
  eTot : Nat
  portGe3 : Bool
  d0 : V302
  d1 : V302
  svX : V302
  svY : V302
  fSddX : Nat
  fSddY : Nat
  sec0Nodes : Array D2NdKey2
  sec0Trans : Array D2RawTrans
  sec1Nodes : Array D2NdKey2
  sec1Trans : Array D2RawTrans
  sec0Ends : Array Nat
  sec1Ends : Array Nat
  fansX : Array D2RawFan
  fansY : Array D2RawFan
  joins : Array D2JoinSpec
  deriving Inhabited

structure D2BuilderState where
  ieMap : K2Map IE302 Nat
  ieList : Array IE302
  fMap : K2Map FSpecKey302 Nat
  fList : Array FSpecKey302
  bMap : K2Map BSpecKey302 Nat
  bList : Array BSpecKey302
  secTag : Bool
  xySplitReq : Bool
  tieC6Ie : Bool
  keepO3Gb : Bool
  hasH3 : Bool
  e1Flag : Bool
  forbidC200 : Bool
  mFrac : Rat
  deriving Inhabited

@[inline] def D2BuilderState.getIE (st : D2BuilderState) (k : IE302) : Nat × D2BuilderState :=
  match st.ieMap.find? k with
  | some id => (id, st)
  | none =>
    let id := st.ieList.size
    (id, { st with ieMap := st.ieMap.insert k id, ieList := st.ieList.push k })

def sortCorners3 (c0 c1 c2 : Corner302) : Corner302 × Corner302 × Corner302 × Nat × Nat × Nat :=
  let (a0, i0, a1, i1) := if Corner302.cmp c0 c1 != .gt then (c0, 0, c1, 1) else (c1, 1, c0, 0)
  let (a1, i1, a2, i2) := if Corner302.cmp a1 c2 != .gt then (a1, i1, c2, 2) else (c2, 2, a1, i1)
  let (a0, i0, a1, i1) := if Corner302.cmp a0 a1 != .gt then (a0, i0, a1, i1) else (a1, i1, a0, i0)
  (a0, a1, a2, i0, i1, i2)

def D2BuilderState.regFace (st : D2BuilderState) (ft : Nat) (c0 c1 c2 : Corner302)
    (gl0 : List (Nat × Nat × Rat) := []) : Nat × D2BuilderState :=
  let (s0, s1, s2, i0, i1, _) := sortCorners3 c0 c1 c2
  let gl : Array (Nat × Nat × Rat) :=
    if gl0.isEmpty then #[]
    else
      let remap (oi : Nat) : Nat := if oi == i0 then 0 else if oi == i1 then 1 else 2
      let mapped := gl0.filterMap fun (oi, gi, cf) =>
        if cf.num == 0 then none else some (remap oi, gi, cf)
      -- Simple insertion sort by (slot, gi)
      let ins (x : Nat × Nat × Rat) (acc : List (Nat × Nat × Rat)) : List (Nat × Nat × Rat) :=
        let le (a b : Nat × Nat × Rat) := a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
        let rec go : List (Nat × Nat × Rat) → List (Nat × Nat × Rat)
          | [] => [x]
          | y :: ys => if le x y then x :: y :: ys else y :: go ys
        go acc
      (mapped.foldl (fun acc x => ins x acc) []).toArray
  let key : FSpecKey302 := ⟨ft, s0, s1, s2, gl⟩
  match st.fMap.find? key with
  | some id => (id, st)
  | none =>
    let id := st.fList.size
    (id, { st with fMap := st.fMap.insert key id, fList := st.fList.push key })

def sortRatPairs (xs : List (Nat × Rat)) : Array (Nat × Rat) :=
  let ins (x : Nat × Rat) (acc : List (Nat × Rat)) : List (Nat × Rat) :=
    let rec go : List (Nat × Rat) → List (Nat × Rat)
      | [] => [x]
      | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: go ys
    go acc
  (xs.foldl (fun acc x => ins x acc) []).toArray

def D2BuilderState.regBnd (st : D2BuilderState) (ou ov : V302) (ekOO : E302)
    (gL gf1i gf1j : List (Nat × Rat)) (isCut : Bool) : Nat × D2BuilderState :=
  let key : BSpecKey302 := ⟨ou, ov, ekOO, sortRatPairs gL, sortRatPairs gf1i, sortRatPairs gf1j, isCut⟩
  match st.bMap.find? key with
  | some id => (id, st)
  | none =>
    let id := st.bList.size
    (id, { st with bMap := st.bMap.insert key id, bList := st.bList.push key })

/-- Sector vertex signature `(xb, g, tp, sjt, pt)` already declared above. -/

def svOf302 (secTag xyOn : Bool) (s : Sig302) : V302 :=
  if xyOn && s.xb == 11 then ⟨11, [Int.ofNat s.g]⟩
  else if xyOn && s.xb == 12 then ⟨12, [Int.ofNat s.g]⟩
  else if s.tp != 0 then
    if secTag then ⟨13, [Int.ofNat s.sjt, Int.ofNat s.pt, Int.ofNat s.g]⟩
    else ⟨13, [0, Int.ofNat s.g]⟩
  else if s.xb == 1 || s.xb == 11 || s.xb == 12 then ⟨10, [1, Int.ofNat s.g]⟩
  else if secTag then ⟨10, [Int.ofNat s.sjt, Int.ofNat s.pt, Int.ofNat s.g]⟩
  else ⟨10, [0, Int.ofNat s.g]⟩

def oBetween302 (secTag xyOn : Bool) (s1 s2 : Sig302) (sj lOff Lj gX gY : Nat) : V302 :=
  if xyOn && sj == 0 && lOff == 0 then if gX == 0 then ⟨4, []⟩ else ⟨6, []⟩
  else if xyOn && sj == 1 && lOff == Lj then if gX == 0 then ⟨4, []⟩ else ⟨5, []⟩
  else if xyOn && sj == 0 && lOff == Lj then if gY == 0 then ⟨7, []⟩ else ⟨8, []⟩
  else if xyOn && sj == 1 && lOff == 0 then if gY == 0 then ⟨7, []⟩ else ⟨9, []⟩
  else
    let sjt : Int := if secTag then Int.ofNat sj else 0
    if s1.g == 0 || s2.g == 0 then
      if !xyOn && (lOff == 0 || lOff == Lj) then ⟨3, [0]⟩ else ⟨3, [sjt]⟩
    else if secTag then
      let atEnd := (lOff == 0 && ((sj == 0 && gX > 0) || (sj == 1 && gY > 0))) ||
                   (lOff == Lj && ((sj == 0 && gY > 0) || (sj == 1 && gX > 0)))
      if !xyOn && atEnd then
        ⟨2, [Int.ofNat (min s1.g 2), Int.ofNat (min s2.g 2), Int.ofNat s1.tp, Int.ofNat s2.tp]⟩
      else
        ⟨2, [sjt, Int.ofNat (min s1.g 2), Int.ofNat (min s2.g 2), Int.ofNat s1.tp, Int.ofNat s2.tp]⟩
    else
      ⟨2, [Int.ofNat (min s1.g 2), Int.ofNat (min s2.g 2), Int.ofNat s1.tp, Int.ofNat s2.tp]⟩

def o3Label302 (secTag keepO3Gb : Bool) (g pos tp gbp gbn sjt pt : Nat) : V302 :=
  let (gb0, gb1) := if keepO3Gb then (Int.ofNat gbp, Int.ofNat gbn) else (0, 0)
  if secTag then ⟨1, [Int.ofNat sjt, Int.ofNat pt, Int.ofNat tp, Int.ofNat g, Int.ofNat pos, gb0, gb1]⟩
  else ⟨1, [Int.ofNat tp, Int.ofNat g, Int.ofNat pos, gb0, gb1]⟩

@[inline] def soKey302 (sub : Nat) (sv o : V302) (gVal : Nat) : E302 :=
  if gVal == 0 then ⟨4, 0, sv, o⟩ else ⟨3, sub, sv, o⟩

@[inline] def sdKey302 (sub : Nat) (tau : V302) : E302 :=
  ⟨2, sub, tau, ⟨0, []⟩⟩

def buildSooCost302 (st0 : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bkt : D2Bucket) (sig : Sig302) (oL oR : V302) (gbp gbn : Nat) (xyOn : Bool)
    (gLC : List (Nat × Rat)) (endRole : Option Nat) (firstRadGf1i : List (Nat × Rat)) :
    V302 × List Nat × List Nat × List D2CutOption × D2BuilderState :=
  let sv := svOf302 st0.secTag xyOn sig
  if sig.g == 0 then (sv, [], [], [], st0)
  else
    let g := sig.g
    let oSeq := (oL :: (List.range (g - 1)).map (fun p => o3Label302 st0.secTag st0.keepO3Gb g p sig.tp gbp gbn sig.sjt sig.pt)) ++ [oR]
    let m2 := st0.mFrac * st0.mFrac
    let (fs, bs, cs, stF) := (List.range g).foldl (fun (fAcc, bAcc, cAcc, s) ai =>
      let oa := oSeq.getD ai default
      let ob := oSeq.getD (ai + 1) default
      let ekOO : E302 := ⟨0, 0, oa, ob⟩
      let eka := soKey302 (if ai == 0 then 0 else 2) sv oa g
      let ekb := soKey302 (if ai == g - 1 then 1 else 2) sv ob g
      let glL : List (Nat × Nat × Rat) :=
        match endRole with
        | none => []
        | some role =>
          bktGams.foldl (fun acc gi =>
            let gm := gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let cw := VoronoiK2.ratDiv (mkRat 4 1) (if role == 0 then gm.wa else gm.wd)
            if uHere < g && ai == uHere then (2, gi, cw) :: acc
            else if uHere == g && ai == g - 1 then (1, gi, cw) :: acc
            else acc) []
      let (fi, s1) := s.regFace 2 ⟨sv, some ekOO, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
      let (gLB, gf1iB, gf1jB) :=
        match endRole with
        | none => (gLC, if ai == 0 then firstRadGf1i else [], [])
        | some role =>
          bktGams.foldl (fun (glA, giA, gjA) gi =>
            let gm := gamMeta.getD gi default
            let uHere := if role == 0 then gm.uX else gm.uY
            let inArc :=
              if role == 0 then (if gm.side == 0 then ai ≥ uHere else ai < uHere)
              else (if gm.side == 0 then ai < uHere else ai ≥ uHere)
            let glA' := if inArc && gm.Ak.num != 0 then (gi, (mkRat (-4) 1) * m2 * gm.Ak) :: glA else glA
            if gm.ck.num == 0 then (glA', giA, gjA)
            else
              let giA1 := if uHere < g && ai == uHere then (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA else giA
              let gjA1 := if uHere == g && ai == g - 1 then (gi, (mkRat 4 1) * st0.mFrac * gm.ck) :: gjA else gjA
              let giA2 := if bkt.gX == 0 && bkt.L0 == 0 && role == 1 && ai == 0 then
                (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA1 else giA1
              let giA3 := if bkt.gY == 0 && bkt.L1 == 0 && role == 0 && ai == 0 then
                (gi, (mkRat (-4) 1) * st0.mFrac * gm.ck) :: giA2 else giA2
              (glA', giA3, gjA1)) ([], [], [])
      let (biO, s2) := s1.regBnd oa ob ekOO gLB gf1iB gf1jB false
      if !s2.e1Flag then (fAcc ++ [fi], bAcc ++ [biO], cAcc, s2)
      else
        let ekCut : E302 := ⟨1, 0, oa, ob⟩
        let (fiC, s3) := s2.regFace 2 ⟨sv, some ekCut, 1, none, 0⟩ ⟨oa, some ekb, -1, none, 0⟩ ⟨ob, some eka, 1, none, 0⟩ glL
        let (biC, s4) := s3.regBnd oa ob ekCut gLB gf1iB gf1jB true
        (fAcc ++ [fi], bAcc ++ [biO], cAcc ++ [⟨fi, biO, fiC, biC⟩], s4)) ([], [], [], st0)
    (sv, fs, bs, cs, stF)

def getC2_302 (st0 : D2BuilderState) (s1 s2 : Sig302) (oR tau : V302) (sj : Nat) (xyOn : Bool)
    (glSo1 glSo2 : List (Nat × Rat)) : List Nat × List Nat × D2BuilderState :=
  let sv1 := svOf302 st0.secTag xyOn s1
  let sv2 := svOf302 st0.secTag xyOn s2
  let ekSd1 := sdKey302 (if s1.xb == 0 then 0 else 2) tau
  let ekSd2 := sdKey302 (if s2.xb == 0 then 0 else 1) tau
  let ieKey : IE302 :=
    if st0.secTag || xyOn then ⟨0, true, if st0.secTag then Int.ofNat sj else 0, [sv1, sv2], [], 0, 0⟩
    else ⟨0, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0], 0, 0⟩
  let (eid, st1) := st0.getIE ieKey
  let (f1, st2) := st1.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eid, 1⟩
  let glF2 := glSo1.map (fun (gi, cf) => (2, gi, cf)) ++ glSo2.map (fun (gi, cf) => (0, gi, cf))
  let (f2, st3) := st2.regFace 3 ⟨sv1, some (soKey302 0 sv2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some eid, -1⟩ ⟨sv2, some (soKey302 1 sv1 oR s1.g), 1, none, 0⟩ glF2
  ([f1, f2], [eid], st3)

def getC4_302 (st0 : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gT : Nat) (oL oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    List Nat × List Nat × List D2CutOption × List Nat × List V302 × D2BuilderState :=
  let sjt := if st0.secTag then sj else 0
  let sT : Sig302 := ⟨0, gT, 1, sjt, 0⟩
  let sv1 := svOf302 st0.secTag xyOn s1
  let sv2 := svOf302 st0.secTag xyOn s2
  let svT := svOf302 st0.secTag xyOn sT
  let ekSd1 := sdKey302 (if s1.xb == 0 then 0 else 2) tau
  let ekSd2 := sdKey302 (if s2.xb == 0 then 0 else 1) tau
  let mkIE (tg : Nat) : IE302 :=
    if st0.secTag || xyOn then ⟨tg, true, Int.ofNat sjt, [sv1, sv2, svT], [], 0, 0⟩
    else ⟨tg, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svT.a.getD 1 0], 0, 0⟩
  let (eR, st1) := st0.getIE (mkIE 3)
  let (eL, st2) := st1.getIE (mkIE 2)
  let (e2, st3) := st2.getIE (mkIE 1)
  let (fDss, st4) := st3.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some eR, 1⟩
  let (fSss, st5) := st4.regFace 4 ⟨sv1, none, 0, some e2, 1⟩ ⟨svT, none, 0, some eR, -1⟩ ⟨sv2, none, 0, some eL, 1⟩
  let (fOL, st6) := st5.regFace 3 ⟨sv1, some (soKey302 0 svT oL gT), -1, none, 0⟩
    ⟨oL, none, 0, some eL, -1⟩ ⟨svT, some (soKey302 1 sv1 oL s1.g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf))
  let (fOR, st7) := st6.regFace 3 ⟨svT, some (soKey302 0 sv2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some e2, -1⟩ ⟨sv2, some (soKey302 1 svT oR gT), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf))
  let (_, fSoo, bSoo, cSoo, st8) := buildSooCost302 st7 gamMeta bktGams bkt sT oL oR
    (max 1 (min s1.g 2)) (max 1 (min s2.g 2)) xyOn gLC none firstRad
  ([fDss, fSss, fOL, fOR] ++ fSoo, bSoo, cSoo, [eR, eL, e2], [svT], st8)

def getC6_302 (st0 : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat) (bkt : D2Bucket)
    (s1 s2 : Sig302) (gA gB diag : Nat) (oL oM oR tau : V302) (sj : Nat) (xyOn : Bool)
    (gLC glSo1 glSo2 firstRad : List (Nat × Rat)) :
    List Nat × List Nat × List D2CutOption × List Nat × List V302 × D2BuilderState :=
  let sjt := if st0.secTag then sj else 0
  let sA : Sig302 := ⟨0, gA, 1, sjt, if st0.secTag then 1 else 0⟩
  let sB : Sig302 := ⟨0, gB, 1, sjt, if st0.secTag then 2 else 0⟩
  let sv1 := svOf302 st0.secTag xyOn s1
  let sv2 := svOf302 st0.secTag xyOn s2
  let svA := svOf302 st0.secTag xyOn sA
  let svB := svOf302 st0.secTag xyOn sB
  let ekSd1 := sdKey302 (if s1.xb == 0 then 0 else 2) tau
  let ekSd2 := sdKey302 (if s2.xb == 0 then 0 else 1) tau
  let (e12, e1A, eAB, eB2, eDg, st5) :=
    if st0.tieC6Ie then
      let useSec := st0.secTag || xyOn
      let mk (tg : Nat) (u v : V302) : IE302 :=
        ⟨tg, true, if useSec then Int.ofNat sjt else 0, [u, v], [], 0, 0⟩
      let (a, s1_) := st0.getIE (mk 5 sv1 sv2)
      let (b, s2_) := s1_.getIE (mk 6 sv1 svA)
      let (c, s3_) := s2_.getIE (mk 7 svA svB)
      let (d, s4_) := s3_.getIE (mk 8 svB sv2)
      let (e, s5_) := s4_.getIE (if diag == 0 then mk 9 sv1 svB else mk 10 svA sv2)
      (a, b, c, d, e, s5_)
    else
      let useSec := st0.secTag || xyOn
      let mk (suf : Nat) : IE302 :=
        if useSec then ⟨4, true, Int.ofNat sjt, [sv1, sv2, svA, svB], [], Int.ofNat diag, suf⟩
        else ⟨4, false, 0, [], [sv1.a.getD 1 0, sv2.a.getD 1 0, svA.a.getD 1 0, svB.a.getD 1 0], Int.ofNat diag, suf⟩
      let (a, s1_) := st0.getIE (mk 0)
      let (b, s2_) := s1_.getIE (mk 1)
      let (c, s3_) := s2_.getIE (mk 2)
      let (d, s4_) := s3_.getIE (mk 3)
      let (e, s5_) := s4_.getIE (mk 4)
      (a, b, c, d, e, s5_)
  let (fDss, st6) := st5.regFace 0 ⟨sv1, some ekSd2, 1, none, 0⟩ ⟨sv2, some ekSd1, -1, none, 0⟩ ⟨tau, none, 0, some e12, 1⟩
  let (fS1, fS2, st8) :=
    if diag == 0 then
      let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some eDg, 1⟩
      let (fb, s8) := s7.regFace 4 ⟨sv1, none, 0, some eAB, 1⟩ ⟨svA, none, 0, some eDg, -1⟩ ⟨svB, none, 0, some e1A, 1⟩
      (fa, fb, s8)
    else
      let (fa, s7) := st6.regFace 4 ⟨sv1, none, 0, some eDg, 1⟩ ⟨svA, none, 0, some e12, -1⟩ ⟨sv2, none, 0, some e1A, 1⟩
      let (fb, s8) := s7.regFace 4 ⟨svA, none, 0, some eB2, 1⟩ ⟨svB, none, 0, some eDg, -1⟩ ⟨sv2, none, 0, some eAB, 1⟩
      (fa, fb, s8)
  let (fOL, st9) := st8.regFace 3 ⟨sv1, some (soKey302 0 svA oL gA), -1, none, 0⟩
    ⟨oL, none, 0, some e1A, -1⟩ ⟨svA, some (soKey302 1 sv1 oL s1.g), 1, none, 0⟩
    (glSo1.map fun (gi, cf) => (2, gi, cf))
  let (fOM, st10) := st9.regFace 3 ⟨svA, some (soKey302 0 svB oM gB), -1, none, 0⟩
    ⟨oM, none, 0, some eAB, -1⟩ ⟨svB, some (soKey302 1 svA oM gA), 1, none, 0⟩
  let (fOR, st11) := st10.regFace 3 ⟨svB, some (soKey302 0 sv2 oR s2.g), -1, none, 0⟩
    ⟨oR, none, 0, some eB2, -1⟩ ⟨sv2, some (soKey302 1 svB oR gB), 1, none, 0⟩
    (glSo2.map fun (gi, cf) => (0, gi, cf))
  let radA := if gA ≥ 1 then firstRad else []
  let radB := if gA == 0 && gB ≥ 1 then firstRad else []
  let (_, fA, bA, cA, st12) := buildSooCost302 st11 gamMeta bktGams bkt sA oL oM (max 1 (min s1.g 2)) (max 1 (min gB 2)) xyOn gLC none radA
  let (_, fB, bB, cB, st13) := buildSooCost302 st12 gamMeta bktGams bkt sB oM oR (max 1 (min gA 2)) (max 1 (min s2.g 2)) xyOn gLC none radB
  ([fDss, fS1, fS2, fOL, fOM, fOR] ++ fA ++ fB, bA ++ bB, cA ++ cB, [e12, e1A, eAB, eB2, eDg], [svA, svB], st13)

def cmpD2Nd2 (nds : Array D2NdKey2) (vlist : Array V302) (a b : Nat) : Bool :=
  let na := nds.getD a default
  let nb := nds.getD b default
  let cmpNat (x y : Nat) : Ordering := compare x y
  let ord :=
    match cmpNat na.lCur nb.lCur with
    | .eq =>
      match cmpNat na.eCur nb.eCur with
      | .eq =>
        match cmpNat na.sig.xb nb.sig.xb, cmpNat na.sig.g nb.sig.g, cmpNat na.sig.tp nb.sig.tp,
              cmpNat na.sig.sjt nb.sig.sjt, cmpNat na.sig.pt nb.sig.pt with
        | .eq, .eq, .eq, .eq, .eq =>
          match V302.cmp (vlist.getD na.prevOId default) (vlist.getD nb.prevOId default) with
          | .eq =>
            match cmpNat na.prevG nb.prevG, cmpNat na.foG nb.foG, cmpNat na.foT nb.foT with
            | .eq, .eq, .eq => compare (if na.h3 then 1 else 0) (if nb.h3 then 1 else 0)
            | .eq, .eq, o => o
            | .eq, o, _ => o
            | o, _, _ => o
          | o => o
        | .eq, .eq, .eq, .eq, o => o
        | .eq, .eq, .eq, o, _ => o
        | .eq, .eq, o, _, _ => o
        | .eq, o, _, _, _ => o
        | o, _, _, _, _ => o
      | o => o
    | o => o
  ord == .lt

def buildOneSector302Exact (st0 : D2BuilderState) (cert : K302FullCert) (gamMeta : Array GamMeta302)
    (bktGams : List Nat) (bkt : D2Bucket) (eTot sj aj Lj : Nat) (tau : V302)
    (sStart sEnd : Sig302) (xyOn : Bool) (gLC gx0Gl gy0Gl radX radY : List (Nat × Rat)) :
    Array D2NdKey2 × Array D2RawTrans × Array Nat × D2BuilderState :=
  let sMaxEff := if cert.hd.ac6 then 2 else if cert.hd.ac4 then 1 else 0
  let sjt := if st0.secTag then sj else 0
  let rootKey : D2NdKey2 := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, false⟩
  let internV (vm : K2Map V302 Nat) (vl : Array V302) (v : V302) : Nat × K2Map V302 Nat × Array V302 :=
    match vm.find? v with
    | some id => (id, vm, vl)
    | none => let id := vl.size; (id, vm.insert v id, vl.push v)
  let internN (mp : K2Map D2NdKey2 Nat) (nds : Array D2NdKey2) (k : D2NdKey2) : Nat × Bool × K2Map D2NdKey2 Nat × Array D2NdKey2 :=
    match mp.find? k with
    | some id => (id, false, mp, nds)
    | none => let id := nds.size; (id, true, mp.insert k id, nds.push k)
  let stepRes := (List.range aj).foldl (fun (nds, trs, mp, vmp, vlist, curIds, s) t =>
    let remVerts := if aj ≥ t + 2 then aj - 2 - t else 0
    let remEdges := aj - 1 - t
    let glSo1 := if sj == 0 && t == 0 then gx0Gl else []
    let glSo2 := if sj == 0 && t == aj - 1 then gy0Gl else []
    let nxtOpts : List Sig302 :=
      if t == aj - 1 then [sEnd]
      else (List.range (cert.hd.gmc + 1)).map (fun g => ⟨0, g, 0, sjt, 0⟩)
    let sortedCurIds := if t == 0 || curIds.size ≤ 1 then curIds else curIds.mergeSort (cmpD2Nd2 nds vlist)
    let (nds1, trs1, mp1, vmp1, vlist1, nxtIds, s1) := sortedCurIds.foldl (fun (nA, tA, mA, vmA, vlA, nxA, sA) srcId =>
      let nd := nA.getD srcId default
      let sCur : Sig302 := if t == 0 then sStart else nd.sig
      let lCur := if t == 0 then 0 else nd.lCur
      let eCur := if t == 0 then 0 else nd.eCur
      let lBefore := if t > 0 then lCur - sCur.g else 0
      let needRad := if sj == 0 && lBefore == 0 then radX else if sj == 1 && lBefore == 0 then radY else []
      let radScur := if t > 0 && sCur.g > 0 then needRad else []
      let radBlk := if t > 0 && sCur.g > 0 then [] else needRad
      let prevOV : V302 := if t == 0 then default else vlA.getD nd.prevOId default
      nxtOpts.foldl (fun (nB, tB, mB, vmB, vlB, nxB, sB) sNxt =>
        let gAddV := if t < aj - 1 then sNxt.g else 0
        let h3V := sB.hasH3 && t < aj - 1 && sNxt.g ≥ cert.hd.gmm
        let emitCand (stX : D2BuilderState) (nX : Array D2NdKey2) (tX : Array D2RawTrans)
            (mX : K2Map D2NdKey2 Nat) (vmX : K2Map V302 Nat) (vlX : Array V302) (nxX : Array Nat)
            (bk : D2BlockKind) (de dl : Nat) (oBlkL oBlkR : V302)
            (oRG oRT oLG oLT : Nat) (fb bb : List Nat) (cb : List D2CutOption)
            (ieb : List Nat) (svb : List V302) (h3B : Bool) :=
          let lN := lCur + gAddV + dl
          let eN := eCur + de
          let h3N := nd.h3 || h3V || h3B
          let (svsP, fsAll, bsAll, csAll, stY) :=
            if t > 0 then
              let (_, fsC, bsC, csC, stC) := buildSooCost302 stX gamMeta bktGams bkt sCur prevOV oBlkL
                (max 1 nd.prevG) (max 1 oRG) xyOn gLC none radScur
              (svb ++ [svOf302 stX.secTag xyOn sCur], fb ++ fsC, bb ++ bsC, cb ++ csC, stC)
            else (svb, fb, bb, cb, stX)
          let foG := if t == 0 then oRG else nd.foG
          let foT := if t == 0 then oRT else nd.foT
          if t == aj - 1 then
            let endK : D2NdKey2 := ⟨aj, 2, 0, eN, ⟨0, 0, 0, 0, 0⟩, 0, 0, foG, foT, oLG, oLT, sB.hasH3 && h3N⟩
            let (dstId, isNew, mY, nY) := internN mX nX endK
            let tr : D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
            (nY, tX.push tr, mY, vmX, vlX, if isNew then nxX.push dstId else nxX, stY)
          else
            let (oid, vmY, vlY) := internV vmX vlX oBlkR
            let midK : D2NdKey2 := ⟨t + 1, 1, lN, eN, sNxt, oid, oLG, foG, foT, 0, 0, h3N⟩
            let (dstId, isNew, mY, nY) := internN mX nX midK
            let tr : D2RawTrans := ⟨srcId, dstId, bk, fsAll.toArray, bsAll.toArray, csAll.toArray, ieb.toArray, svsP.toArray, de⟩
            (nY, tX.push tr, mY, vmY, vlY, if isNew then nxX.push dstId else nxX, stY)
        -- C2
        let (nC, tC, mC, vmC, vlC, nxC, sC) :=
          if sB.forbidC200 && sCur.xb == 0 && sNxt.xb == 0 && sCur.g == 0 && sNxt.g == 0 then
            (nB, tB, mB, vmB, vlB, nxB, sB)
          else
            let lN := lCur + gAddV
            let maxERem := min (eTot - eCur) (remEdges * sMaxEff)
            let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
            if !okL then (nB, tB, mB, vmB, vlB, nxB, sB)
            else
              let oR := oBetween302 sB.secTag xyOn sCur sNxt sj lCur Lj bkt.gX bkt.gY
              let (f2, ie2, s2) := getC2_302 sB sCur sNxt oR tau sj xyOn glSo1 glSo2
              emitCand s2 nB tB mB vmB vlB nxB .c2 0 0 oR oR
                (min sNxt.g 2) sNxt.tp (min sCur.g 2) sCur.tp f2 [] [] ie2 [] false
        -- C4
        let (nD, tD, mD, vmD, vlD, nxD, sD) :=
          if !cert.hd.ac4 || eCur + 1 > eTot then (nC, tC, mC, vmC, vlC, nxC, sC)
          else
            let maxERem := min (eTot - (eCur + 1)) (remEdges * sMaxEff)
            (List.range cert.hd.gmt).foldl (fun (nx, tx, mx, vmx, vlx, nxx, sx) gT0 =>
              let gT := gT0 + 1
              let lN := lCur + gAddV + gT
              let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
              if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
              else
                let sT : Sig302 := ⟨0, gT, 1, sjt, 0⟩
                let oL := oBetween302 sx.secTag xyOn sCur sT sj lCur Lj bkt.gX bkt.gY
                let oR := oBetween302 sx.secTag xyOn sT sNxt sj (lCur + gT) Lj bkt.gX bkt.gY
                let (f4, b4, c4, ie4, sv4, sx') := getC4_302 sx gamMeta bktGams bkt sCur sNxt gT oL oR tau sj xyOn gLC glSo1 glSo2 radBlk
                emitCand sx' nx tx mx vmx vlx nxx .c4 1 gT oL oR
                  (min gT 2) 1 (min gT 2) 1 f4 b4 c4 ie4 sv4 (sx'.hasH3 && gT ≥ cert.hd.gmm))
              (nC, tC, mC, vmC, vlC, nxC, sC)
        -- C6
        if !cert.hd.ac6 || eCur + 2 > eTot then (nD, tD, mD, vmD, vlD, nxD, sD)
        else
          let maxERem := min (eTot - (eCur + 2)) (remEdges * sMaxEff)
          (List.range (cert.hd.gmt + 1)).foldl (fun accA gA =>
            (List.range (cert.hd.gmt + 1)).foldl (fun (nx, tx, mx, vmx, vlx, nxx, sx) gB =>
              let lN := lCur + gAddV + gA + gB
              let okL := if t < aj - 1 then lN ≤ Lj && Lj - lN ≤ remVerts * cert.hd.gmc + maxERem * cert.hd.gmt else lN == Lj
              if !okL then (nx, tx, mx, vmx, vlx, nxx, sx)
              else
                let sA : Sig302 := ⟨0, gA, 1, sjt, if sx.secTag then 1 else 0⟩
                let sB : Sig302 := ⟨0, gB, 1, sjt, if sx.secTag then 2 else 0⟩
                let oL := oBetween302 sx.secTag xyOn sCur sA sj lCur Lj bkt.gX bkt.gY
                let oM := oBetween302 sx.secTag xyOn sA sB sj (lCur + gA) Lj bkt.gX bkt.gY
                let oR := oBetween302 sx.secTag xyOn sB sNxt sj (lCur + gA + gB) Lj bkt.gX bkt.gY
                let h3C6 := sx.hasH3 && (gA ≥ cert.hd.gmm || gB ≥ cert.hd.gmm)
                [0, 1].foldl (fun (ny, ty, my, vmy, vly, nxy, sy) dg =>
                  let (f6, b6, c6, ie6, sv6, sy') := getC6_302 sy gamMeta bktGams bkt sCur sNxt gA gB dg oL oM oR tau sj xyOn gLC glSo1 glSo2 radBlk
                  emitCand sy' ny ty my vmy vly nxy (.c6 (dg != 0)) 2 (gA + gB) oL oR
                    (min gA 2) (if gA == 0 then 0 else 1) (min gB 2) (if gB == 0 then 0 else 1) f6 b6 c6 ie6 sv6 h3C6)
                  (nx, tx, mx, vmx, vlx, nxx, sx)) accA)
            (nD, tD, mD, vmD, vlD, nxD, sD)) (nA, tA, mA, vmA, vlA, nxA, sA)) (nds, trs, mp, vmp, vlist, #[], s)
    (nds1, trs1, mp1, vmp1, vlist1, nxtIds, s1)) (#[rootKey], #[], (K2Map.empty 64).insert rootKey 0, K2Map.empty 32, #[], #[0], st0)
  let (ndsRaw, trsRaw, _, _, _, endIdsRaw, stF) := stepRes
  -- Backward reachability filter (exact mirror of `can_end` pruning!)
  Id.run do
    let mut canEnd := Array.replicate ndsRaw.size false
    for eid in endIdsRaw do
      canEnd := canEnd.set! eid true
    for k in [0:trsRaw.size] do
      let tr := trsRaw.getD (trsRaw.size - 1 - k) default
      if canEnd.getD tr.dst false then
        canEnd := canEnd.set! tr.src true
    let mut oldToNew := Array.replicate ndsRaw.size 0
    let mut keepNds : Array D2NdKey2 := #[]
    for i in [0:ndsRaw.size] do
      if canEnd.getD i false then
        oldToNew := oldToNew.set! i keepNds.size
        keepNds := keepNds.push (ndsRaw.getD i default)
    let keepTrs := trsRaw.foldl (fun acc tr =>
      if canEnd.getD tr.src false && canEnd.getD tr.dst false then
        acc.push { tr with src := oldToNew.getD tr.src 0, dst := oldToNew.getD tr.dst 0 }
      else acc) #[]
    let keepEnds := endIdsRaw.foldl (fun acc eid =>
      if canEnd.getD eid false then acc.push (oldToNew.getD eid 0) else acc) #[]
    return (keepNds, keepTrs, keepEnds, stF)

def buildOneBucket302 (st0 : D2BuilderState) (cert : K302FullCert) (gamMeta : Array GamMeta302)
    (bktGams : List Nat) (bi : Nat) (bkt : D2Bucket) : D2BuiltBkt × D2BuilderState :=
  let xyOn := st0.xySplitReq && bkt.L0 ≥ 1 && bkt.L1 ≥ 1
  let d0 : V302 := ⟨0, [Int.ofNat (bkt.a0 + 2)]⟩
  let d1 : V302 := ⟨0, [Int.ofNat (bkt.a1 + 2)]⟩
  let eTot := cert.hd.nTarget - cert.hd.B - 2 - bkt.a0 - bkt.a1
  let sX : Sig302 := ⟨if xyOn then 11 else 1, bkt.gX, 0, 0, 0⟩
  let sY : Sig302 := ⟨if xyOn then 12 else 1, bkt.gY, 0, 0, 0⟩
  let svX := svOf302 st0.secTag xyOn sX
  let svY := svOf302 st0.secTag xyOn sY
  let (glX, glY) := bktGams.foldl (fun (gx, gy) gi =>
    let gm := gamMeta.getD gi default
    let m1wb := VoronoiK2.ratDiv (mkRat (-1) 1) gm.wb
    let p2wb := VoronoiK2.ratDiv (mkRat 2 1) gm.wb
    let m1wc := VoronoiK2.ratDiv (mkRat (-1) 1) gm.wc
    let p2wc := VoronoiK2.ratDiv (mkRat 2 1) gm.wc
    ((0, gi, m1wb) :: (1, gi, p2wb) :: (2, gi, p2wb) :: gx,
     (0, gi, m1wc) :: (1, gi, p2wc) :: (2, gi, p2wc) :: gy)) ([], [])
  let (fSddX, st1) := st0.regFace 1 ⟨svX, none, 0, none, 0⟩ ⟨d0, some (sdKey302 1 d1), -1, none, 0⟩ ⟨d1, some (sdKey302 2 d0), 1, none, 0⟩ glX
  let (fSddY, st2) := st1.regFace 1 ⟨svY, none, 0, none, 0⟩ ⟨d1, some (sdKey302 1 d0), -1, none, 0⟩ ⟨d0, some (sdKey302 2 d1), 1, none, 0⟩ glY
  let m2 := st2.mFrac * st2.mFrac
  let gL0 := bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default
    if gm.side == 0 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
  let gL1 := bktGams.filterMap fun gi =>
    let gm := gamMeta.getD gi default
    if gm.side == 1 && gm.Ak.num != 0 then some (gi, (mkRat (-4) 1) * m2 * gm.Ak) else none
  let gx0Gl := if bkt.gX == 0 then bktGams.map fun gi => (gi, VoronoiK2.ratDiv (mkRat 4 1) (gamMeta.getD gi default).wa) else []
  let gy0Gl := if bkt.gY == 0 then bktGams.map fun gi => (gi, VoronoiK2.ratDiv (mkRat 4 1) (gamMeta.getD gi default).wd) else []
  let radX := if bkt.gX == 0 && bkt.L0 ≥ 1 then
    bktGams.filterMap fun gi => let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none
  else []
  let radY := if bkt.gY == 0 && bkt.L1 ≥ 1 then
    bktGams.filterMap fun gi => let gm := gamMeta.getD gi default; if gm.ck.num != 0 then some (gi, (mkRat (-4) 1) * st2.mFrac * gm.ck) else none
  else []
  let portGe3 := bkt.gX ≥ cert.hd.gmm || bkt.gY ≥ cert.hd.gmm
  let (s0N, s0T, s0E, st3) := buildOneSector302Exact st2 cert gamMeta bktGams bkt eTot 0 bkt.a0 bkt.L0 d0 sX sY xyOn gL0 gx0Gl gy0Gl radX radY
  let (s1N, s1T, s1E, st4) := buildOneSector302Exact st3 cert gamMeta bktGams bkt eTot 1 bkt.a1 bkt.L1 d1 sY sX xyOn gL1 [] [] radX radY
  -- Intern active endpoint fans only for feasible `(e0, e1)` joins
  let initJoin : K2Map (Array Int) Nat × K2Map (Array Int) Nat × Array D2RawFan × Array D2RawFan × Array D2JoinSpec × D2BuilderState :=
    (K2Map.empty 32, K2Map.empty 32, #[], #[], #[], st4)
  let (_, _, fansX, fansY, joins, stC) := s0E.foldl (fun acc0 e0Id =>
    let e0 := s0N.getD e0Id default
    s1E.foldl (fun (fxM, fyM, fXs, fYs, jns, sC) e1Id =>
      let e1 := s1N.getD e1Id default
      if !(e0.eCur + e1.eCur == eTot && (!sC.hasH3 || portGe3 || e0.h3 || e1.h3)) then
        (fxM, fyM, fXs, fYs, jns, sC)
      else
        let kx : Array Int := #[Int.ofNat e1.oLeftG, Int.ofNat e1.oLeftT, Int.ofNat e0.foG, Int.ofNat e0.foT]
        let ky : Array Int := #[Int.ofNat e0.oLeftG, Int.ofNat e0.oLeftT, Int.ofNat e1.foG, Int.ofNat e1.foT]
        let (fxId, fxM', fXs', sC1) :=
          match fxM.find? kx with
          | some id => (id, fxM, fXs, sC)
          | none =>
            let oXL : V302 :=
              if xyOn && bkt.gX ≥ 1 then ⟨5, []⟩
              else if e1.oLeftG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat e1.oLeftG, Int.ofNat (min bkt.gX 2), Int.ofNat e1.oLeftT, 0]⟩
            let oXR : V302 :=
              if xyOn && bkt.gX ≥ 1 then ⟨6, []⟩
              else if e0.foG == 0 || bkt.gX == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat (min bkt.gX 2), Int.ofNat e0.foG, 0, Int.ofNat e0.foT]⟩
            let (_, fs, bs, cs, st') := buildSooCost302 sC gamMeta bktGams bkt sX oXL oXR (max 1 e1.oLeftG) (max 1 e0.foG) xyOn [] (some 0) []
            let id := fXs.size
            (id, fxM.insert kx id, fXs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
        let (fyId, fyM', fYs', sC2) :=
          match fyM.find? ky with
          | some id => (id, fyM, fYs, sC1)
          | none =>
            let oYL : V302 :=
              if xyOn && bkt.gY ≥ 1 then ⟨8, []⟩
              else if e0.oLeftG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat e0.oLeftG, Int.ofNat (min bkt.gY 2), Int.ofNat e0.oLeftT, 0]⟩
            let oYR : V302 :=
              if xyOn && bkt.gY ≥ 1 then ⟨9, []⟩
              else if e1.foG == 0 || bkt.gY == 0 then ⟨3, [0]⟩
              else ⟨2, [Int.ofNat (min bkt.gY 2), Int.ofNat e1.foG, 0, Int.ofNat e1.foT]⟩
            let (_, fs, bs, cs, st') := buildSooCost302 sC1 gamMeta bktGams bkt sY oYL oYR (max 1 e0.oLeftG) (max 1 e1.foG) xyOn [] (some 1) []
            let id := fYs.size
            (id, fyM.insert ky id, fYs.push ⟨fs.toArray, bs.toArray, cs.toArray⟩, st')
        (fxM', fyM', fXs', fYs', jns.push ⟨e0Id, e1Id, fxId, fyId⟩, sC2)) acc0) initJoin
  let res : D2BuiltBkt := {
    bi, bkt, eTot, portGe3, d0, d1, svX, svY, fSddX, fSddY,
    sec0Nodes := s0N, sec0Trans := s0T, sec1Nodes := s1N, sec1Trans := s1T,
    sec0Ends := s0E, sec1Ends := s1E, fansX, fansY, joins
  }
  (res, stC)

/-- Exact GCD/LCM for face rational normalization (zero float!). -/
@[inline] def lcmNat (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else (a / Nat.gcd a b) * b

def normFaceRat302 (p0 lx0 le0 p1 lx1 le1 p2 lx2 le2 : Rat) : FaceKey × Rat :=
  let d0 := lcmNat (lcmNat p0.den lx0.den) le0.den
  let d1 := lcmNat (lcmNat p1.den lx1.den) le1.den
  let d2 := lcmNat (lcmNat p2.den lx2.den) le2.den
  let denC := lcmNat (lcmNat d0 d1) d2
  let scale (q : Rat) : Int := q.num * Int.ofNat (denC / q.den)
  let p0i := scale p0; let p1i := scale p1; let p2i := scale p2
  let ci := min p0i (min p1i p2i)
  let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
    VoronoiK3.sortFace3 (p0i - ci, scale lx0, scale le0) (p1i - ci, scale lx1, scale le1) (p2i - ci, scale lx2, scale le2)
  (⟨Int.ofNat denC, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩, mkRat ci denC)

@[inline] def ceilRatS64 (q : Rat) : Int :=
  cdivPos (q.num * S) (Int.ofNat q.den)

/-- Complete conservation audit on ONE representative join path per active bucket. -/
def auditBucketCons302 (st : D2BuilderState) (gamMeta : Array GamMeta302) (bktGams : List Nat)
    (bb : D2BuiltBkt) : Bool :=
  match bb.joins[0]? with
  | none => true
  | some jn =>
    let tracePath (nds : Array D2NdKey2) (trs : Array D2RawTrans) (target : Nat) : List D2RawTrans :=
      let byDst := trs.foldl (fun (acc : Array (Option D2RawTrans)) tr =>
        match acc.getD tr.dst none with
        | none => acc.set! tr.dst (some tr)
        | some _ => acc) (Array.replicate nds.size none)
      let rec go : Nat → Nat → List D2RawTrans → List D2RawTrans
        | 0, _, acc => acc
        | f + 1, cur, acc =>
          if cur == 0 then acc
          else match byDst.getD cur none with
            | none => acc
            | some tr => go f tr.src (tr :: acc)
      go nds.size target []
    let p0 := tracePath bb.sec0Nodes bb.sec0Trans jn.end0
    let p1 := tracePath bb.sec1Nodes bb.sec1Trans jn.end1
    let fX := bb.fansX.getD jn.fanXIdx ⟨#[], #[], #[]⟩
    let fY := bb.fansY.getD jn.fanYIdx ⟨#[], #[], #[]⟩
    let allFs : List Nat := [bb.fSddX, bb.fSddY] ++
      (p0.flatMap fun tr => tr.fs.toList) ++ (p1.flatMap fun tr => tr.fs.toList) ++
      fX.fs.toList ++ fY.fs.toList
    let allBs : List Nat :=
      (p0.flatMap fun tr => tr.bs.toList) ++ (p1.flatMap fun tr => tr.bs.toList) ++
      fX.bs.toList ++ fY.bs.toList
    let allIes : List Nat :=
      (p0.flatMap fun tr => tr.ies.toList) ++ (p1.flatMap fun tr => tr.ies.toList)
    -- Check edge, phi, IE sign & IE Delaunay counts
    let ekBal : K2Map E302 Int := K2Map.empty 64
    let phiBal : K2Map V302 Int := K2Map.empty 64
    let ieSgn : K2Map (Array Int) Int := K2Map.empty 32
    let ieDeg : K2Map (Array Int) Int := K2Map.empty 32
    let addM {α : Type} [K2Key α] (m : K2Map α Int) (k : α) (dv : Int) : K2Map α Int :=
      m.insert k ((m.find? k).getD 0 + dv)
    let (ek1, is1, id1) := allFs.foldl (fun (em, sm, dm) fi =>
      let fsp := st.fList.getD fi default
      [fsp.c0, fsp.c1, fsp.c2].foldl (fun (eA, sA, dA) cn =>
        let eA' := match cn.ek with | some ek => if cn.sgn != 0 then addM eA ek cn.sgn else eA | none => eA
        let (sA', dA') := match cn.ie with
          | some ei => (addM sA #[Int.ofNat ei] cn.ies, addM dA #[Int.ofNat ei] 1)
          | none => (sA, dA)
        (eA', sA', dA')) (em, sm, dm)) (ekBal, ieSgn, ieDeg)
    let (ek2, pb2) := allBs.foldl (fun (em, pm) bId =>
      let bsp := st.bList.getD bId default
      (addM em bsp.ekOO (-1), addM (addM pm bsp.ou 1) bsp.ov (-1))) (ek1, phiBal)
    let iePi := allIes.foldl (fun pm ei => addM pm #[Int.ofNat ei] 1) (K2Map.empty 32)
    let allZero {α : Type} [K2Key α] (m : K2Map α Int) : Bool :=
      m.buckets.all fun ent => match ent with | none => true | some (_, v) => v == 0
    let okDel :=
      id1.buckets.all (fun ent => match ent with | none => true | some (k, v) => v == 2 * (iePi.find? k).getD 0) &&
      iePi.buckets.all (fun ent => match ent with | none => true | some (k, v) => (id1.find? k).getD 0 == 2 * v)
    if !(allZero ek2 && allZero pb2 && allZero is1 && okDel) then false
    else
      -- Check Eq.(7)-(8) conservation on every active gam entry of this bucket
      let m2 := st.mFrac * st.mFrac
      bktGams.all fun gi =>
        let gm := gamMeta.getD gi default
        let soSum (fl : Array Nat) : Rat :=
          fl.foldl (fun acc fi =>
            let fsp := st.fList.getD fi default
            fsp.gl.foldl (fun a2 (sl, gi_, cf) =>
              if gi_ != gi then a2
              else
                let cn := if sl == 0 then fsp.c0 else if sl == 1 then fsp.c1 else fsp.c2
                match cn.ek with
                | some ek => if ek.tag == 3 || ek.tag == 4 then a2 + cf else a2
                | none => a2) acc) (mkRat 0 1)
        let soX0 := soSum fX.fs
        let soY0 := soSum fY.fs
        let (soX, soY, okInt) := p0.zipIdx.foldl (fun (sx, sy, ok) (tr, idx) =>
          let sv := soSum tr.fs
          if idx == 0 then (sx + sv, sy, ok)
          else if idx == bb.bkt.a0 - 1 then (sx, sy + sv, ok)
          else (sx, sy, ok && sv.num == 0)) (soX0, soY0, true)
        let okS1 := p1.all fun tr => (soSum tr.fs).num == 0
        let (glS, rdS) := allBs.foldl (fun (ga, ra) bId =>
          let bsp := st.bList.getD bId default
          let ga' := bsp.gL.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ga
          let ra1 := bsp.gf1i.foldl (fun a (g_, cf) => if g_ == gi then a + cf else a) ra
          let ra2 := bsp.gf1j.foldl (fun a (g_, cf) => if g_ == gi then a - cf else a) ra1
          (ga', ra2)) (mkRat 0 1, mkRat 0 1)
        let expGl := (mkRat (-4) 1) * m2 * gm.Ak * mkRat (Int.ofNat gm.k) 1
        let expRd := (mkRat (-8) 1) * st.mFrac * gm.ck
        let expSoX := VoronoiK2.ratDiv (mkRat 4 1) gm.wa
        let expSoY := VoronoiK2.ratDiv (mkRat 4 1) gm.wd
        okInt && okS1 && glS == expGl && rdS == expRd && soX == expSoX && soY == expSoY

def allUniqueBuckets (bkts : List D2Bucket) : Bool :=
  let key (b : D2Bucket) : Array Int :=
    #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]
  let rec go (mp : K2Map (Array Int) Unit) : List D2Bucket → Bool
    | [] => true
    | b :: bs =>
      let k := key b
      match mp.find? k with
      | some _ => false
      | none => go (mp.insert k ()) bs
  go (K2Map.empty (max 64 (bkts.length * 2))) bkts

def buildTidBuckets302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : Array (List Nat))
    (bIdxs : List Nat) (ba : Array D2BuiltBkt) (sx : D2BuilderState) (locRev : List Nat) :
    Option (Array D2BuiltBkt × D2BuilderState × List Nat) :=
  match bIdxs with
  | [] => some (ba, sx, locRev.reverse)
  | bi :: rest =>
    let (bb, sx') := buildOneBucket302 sx cert gamMeta (bktGams.getD bi []) bi (cert.activeBkts.getD bi default)
    if !auditBucketCons302 sx' gamMeta (bktGams.getD bi []) bb then none
    else buildTidBuckets302 cert gamMeta bktGams rest (ba.push bb) sx' (ba.size :: locRev)

def buildAllBucketsByBi302 (cert : K302FullCert) (gamMeta : Array GamMeta302) (bktGams : Array (List Nat))
    (bi : Nat) (ba : Array D2BuiltBkt) (sx : D2BuilderState)
    (bktRangeByTid : Array (List Nat)) :
    Option (Array D2BuiltBkt × D2BuilderState × Array (List Nat)) :=
  if bi < cert.activeBkts.size then
    let (bb, sx') := buildOneBucket302 sx cert gamMeta (bktGams.getD bi []) bi (cert.activeBkts.getD bi default)
    if !auditBucketCons302 sx' gamMeta (bktGams.getD bi []) bb then none
    else
      let tid := cert.bktTid.getD bi 0
      let br' := bktRangeByTid.set! tid (ba.size :: bktRangeByTid.getD tid [])
      buildAllBucketsByBi302 cert gamMeta bktGams (bi + 1) (ba.push bb) sx' br'
  else some (ba, sx, bktRangeByTid)
termination_by cert.activeBkts.size - bi

/-- Complete online-K2 two-sector DP verifier across ALL active buckets. -/
@[noinline] def checkK302FullWithMemo (data : Array Int) (memo0 : K2Memo)
    (tolOrd : Int := S / 50000) (tolCut : Int := S / 1000) :
    Option (Nat × Nat × Nat × Nat × Nat × K2Memo) := do
  let cert ← decodeK302FullCert data
  let hd := cert.hd
  if hd.tag != 302 || hd.d != 2 || hd.B + hd.K + hd.d != hd.nTarget || hd.zm != 1 then none
  else if hd.uNum != 218039432 || hd.uDen != 1000000000 || hd.den ≤ 0 || hd.eqDen ≤ 0 then none
  else if hd.gmc == 0 || hd.gmc > 4 || hd.gmt == 0 || hd.gmt > 4 then none
  else if hd.gmm != 0 && hd.gmm != 3 then none
  else if !validD2Flags hd.flags then none
  else if hd.fc200 && (hd.e1f != 0 || !((!hd.ac4 && !hd.ac6) || (2 * hd.K ≤ hd.B + 2 && hd.gmc ≤ 2 && hd.gmt ≤ 2))) then none
  else if cert.bktTid.size != cert.activeBkts.size || cert.tEnts.isEmpty || cert.mothers.isEmpty then none
  else
    let B0 := hd.B - hd.e1f
    let enumB ← enumerateD2Buckets cert.aPairs hd.nTarget hd.B hd.gmc hd.gmt hd.gmm hd.ac4 hd.ac6 hd.e1f hd.zm
    -- Exact bijection check: active & excl nodup, disjoint, union == enumB
    let actList := cert.activeBkts.toList
    if !allUniqueBuckets actList || !allUniqueBuckets cert.exclBkts then none
    if actList.length + cert.exclBkts.length != enumB.size then none
    let bKey (b : D2Bucket) : Array Int :=
      #[Int.ofNat b.a0, Int.ofNat b.a1, Int.ofNat b.L0, Int.ofNat b.L1, Int.ofNat b.gX, Int.ofNat b.gY]
    let actSet := cert.activeBkts.foldl (fun m b => m.insert (bKey b) ()) (K2Map.empty (max 64 (cert.activeBkts.size * 2)))
    let excSet := cert.exclBkts.foldl (fun m b => m.insert (bKey b) ()) (K2Map.empty (max 64 (cert.exclBkts.length * 2)))
    if !allArray enumB (fun b => (actSet.find? (bKey b)).isSome != (excSet.find? (bKey b)).isSome) then none
    -- Online Eq.(8) verification at S = 2^64 + gam verification
    if !allArray cert.eq8Rows (checkD2Eq8Row B0 hd.eqDen) then none
    if !allArray cert.gamEntries (checkD2GamEntry cert.activeBkts cert.eq8Rows) then none
    -- Validate indices
    if !allArray cert.bktTid (fun tid => tid < cert.tEnts.size) then none
    if !allArray cert.tEnts (fun te => te.mid < cert.mothers.size) then none
    -- Build gam metadata & per-bucket gam id lists
    let mut gamMeta : Array GamMeta302 := Array.emptyWithCapacity cert.gamEntries.size
    let mut bktGams : Array (List Nat) := Array.replicate cert.activeBkts.size []
    for gi in [0:cert.gamEntries.size] do
      let g := cert.gamEntries.getD gi default
      let some row := cert.eq8Rows.find? (fun r => r.k == g.k) | none
      let eqD := hd.eqDen.toNat
      gamMeta := gamMeta.push {
        bi := g.bktIdx, uX := g.uX, uY := g.uY, side := g.side, k := g.k
        Ak := mkRat row.aNum eqD, B0k := mkRat row.b0Num eqD, ck := mkRat row.cNum eqD
        wa := mkRat (Int.ofNat g.wa100) 100, wb := mkRat (Int.ofNat g.wb100) 100
        wc := mkRat (Int.ofNat g.wc100) 100, wd := mkRat (Int.ofNat g.wd100) 100
        gInt := g.gInt
      }
      bktGams := bktGams.set! g.bktIdx (gi :: bktGams.getD g.bktIdx [])
    let mFrac : Rat := mkRat (hd.uDen - hd.uNum) hd.uNum.toNat
    let initSt : D2BuilderState := {
      ieMap := K2Map.empty 512, ieList := #[]
      fMap := K2Map.empty 4096, fList := #[]
      bMap := K2Map.empty 2048, bList := #[]
      secTag := hasSecTag hd.flags, xySplitReq := hasXySplit hd.flags
      tieC6Ie := hasTieC6Ie hd.flags, keepO3Gb := hasKeepO3Gb hd.flags
      hasH3 := 3 ≤ hd.gmm, e1Flag := hd.e1f != 0, forbidC200 := hd.fc200, mFrac
    }
    -- Build ALL 8,764 active buckets ONCE in exact `bi = 0..activeBkts.size-1` order
    -- (matches canonical insertion order `old_ie = sorted(used_ie)` bit-for-bit!)
    let (builtAll, st, bktRangeByTidRev) ←
      buildAllBucketsByBi302 cert gamMeta bktGams 0 (Array.emptyWithCapacity cert.activeBkts.size) initSt
        (Array.replicate cert.tEnts.size [])
    let bktRangeByTid := bktRangeByTidRev.map List.reverse
    -- Verify canonical mother slot sizes per mother_id (exact union over referencing buckets!)
    -- Collect live `usedFAll`, `usedBAll`, `usedIeSet` from reachable `builtAll` transitions/fans/faces
    -- (collect only live reachable role keys, excluding pruned dead specs)
    let (usedFAll, usedBAll, usedIeBase) := builtAll.foldl (fun (acc : K2Map Nat Unit × K2Map Nat Unit × K2Map Nat Unit) bb =>
      let (mf0, mb0, mi0) := acc
      let mf1 := mf0.insert bb.fSddX () |>.insert bb.fSddY ()
      let stepTr (a : K2Map Nat Unit × K2Map Nat Unit × K2Map Nat Unit) (tr : D2RawTrans) :=
        let (mf, mb, mi) := a
        let mf' := tr.fs.foldl (fun m fi => m.insert fi ()) mf
        let mb' := tr.bs.foldl (fun m bi => m.insert bi ()) mb
        let (mf'', mb'') := tr.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
        let mi' := tr.ies.foldl (fun m ei => m.insert ei ()) mi
        (mf'', mb'', mi')
      let stepFan (a : K2Map Nat Unit × K2Map Nat Unit × K2Map Nat Unit) (fx : D2RawFan) :=
        let (mf, mb, mi) := a
        let mf' := fx.fs.foldl (fun m fi => m.insert fi ()) mf
        let mb' := fx.bs.foldl (fun m bi => m.insert bi ()) mb
        let (mf'', mb'') := fx.cs.foldl (fun (mx, my) co => (mx.insert co.cutFaceIdx (), my.insert co.cutBndIdx ())) (mf', mb')
        (mf'', mb'', mi)
      let a2 := bb.sec0Trans.foldl stepTr (mf1, mb0, mi0)
      let a3 := bb.sec1Trans.foldl stepTr a2
      let a4 := bb.fansX.foldl stepFan a3
      bb.fansY.foldl stepFan a4)
      (K2Map.empty (max 64 (st.fList.size * 2)), K2Map.empty (max 32 (st.bList.size * 2)), K2Map.empty (max 32 (st.ieList.size * 2)))
    let addFaceIes (m : K2Map Nat Unit) (fi : Nat) : K2Map Nat Unit :=
      let f := st.fList.getD fi default
      [f.c0, f.c1, f.c2].foldl (fun m2 cn =>
        match cn.ie with | some ei => m2.insert ei () | none => m2) m
    let usedIeSet := usedFAll.buckets.foldl (fun (m : K2Map Nat Unit) ent =>
      match ent with | some (fi, _) => addFaceIes m fi | none => m) usedIeBase
    let usedIeIds := (List.range st.ieList.size).foldl (fun (acc : List Nat) ei =>
      if (usedIeSet.find? ei).isSome then ei :: acc else acc) [] |>.reverse
    let vMap0 := builtAll.foldl (fun (m : K2Map V302 Unit) bb =>
      m.insert bb.d0 () |>.insert bb.d1 () |>.insert bb.svX () |>.insert bb.svY ()) (K2Map.empty 256)
    let vMap1 := usedFAll.buckets.foldl (fun (m : K2Map V302 Unit) ent =>
      match ent with
      | some (fi, _) =>
        let f := st.fList.getD fi default
        m.insert f.c0.v () |>.insert f.c1.v () |>.insert f.c2.v ()
      | none => m) vMap0
    let vMap2 := usedBAll.buckets.foldl (fun (m : K2Map V302 Unit) ent =>
      match ent with
      | some (bId, _) =>
        let b := st.bList.getD bId default
        m.insert b.ou () |>.insert b.ov ()
      | none => m) vMap1
    let vListSorted := VoronoiK3.sortDedupOrd (VoronoiK3.collectKeys301 vMap2)
    let eMap0 := usedFAll.buckets.foldl (fun (m : K2Map E302 Unit) ent =>
      match ent with
      | some (fi, _) =>
        let f := st.fList.getD fi default
        [f.c0, f.c1, f.c2].foldl (fun m2 cn =>
          match cn.ek with | some ek => if cn.sgn != 0 then m2.insert ek () else m2 | none => m2) m
      | none => m) (K2Map.empty 512)
    let eMap1 := usedBAll.buckets.foldl (fun (m : K2Map E302 Unit) ent =>
      match ent with
      | some (bId, _) => m.insert (st.bList.getD bId default).ekOO ()
      | none => m) eMap0
    let eListSorted := VoronoiK3.sortDedupOrd (VoronoiK3.collectKeys301 eMap1)
    let pListSorted := VoronoiK3.sortDedupOrd (VoronoiK3.collectKeys301 (usedBAll.buckets.foldl (fun (m : K2Map V302 Unit) ent =>
      match ent with
      | some (bId, _) =>
        let b := st.bList.getD bId default
        m.insert b.ou () |>.insert b.ov ()
      | none => m) (K2Map.empty 128)))
    -- When `cert.mothers.size == 1` (all 60 N30 bundles!), check exact length match directly.
    -- For general `cert.mothers.size > 1`, verify each mother covers its referencing buckets.
    if cert.mothers.size == 1 then
      let mt0 := cert.mothers.getD 0 default
      if mt0.p.size != vListSorted.size || mt0.lx.size != eListSorted.size || mt0.le.size != eListSorted.size ||
         mt0.f1.size != pListSorted.size || mt0.f2.size != pListSorted.size ||
         mt0.ilx.size != usedIeIds.length || mt0.ile.size != usedIeIds.length || mt0.ilam.size != usedIeIds.length then
        none
    let vIdxMap := (List.range vListSorted.size).foldl (fun (m : K2Map V302 Nat) i => m.insert (vListSorted.getD i default) i) (K2Map.empty (max 32 (vListSorted.size * 2)))
    let eIdxMap := (List.range eListSorted.size).foldl (fun (m : K2Map E302 Nat) i => m.insert (eListSorted.getD i default) i) (K2Map.empty (max 32 (eListSorted.size * 2)))
    let pIdxMap := (List.range pListSorted.size).foldl (fun (m : K2Map V302 Nat) i => m.insert (pListSorted.getD i default) i) (K2Map.empty (max 32 (pListSorted.size * 2)))
    let ieIdxMap := usedIeIds.zipIdx.foldl (fun (m : K2Map Nat Nat) (oldEi, pos) => m.insert oldEi pos)
      (K2Map.empty (max 32 (usedIeIds.length * 2)))
    let denN := hd.den.toNat
    let mut memo := memo0
    for tid in [0:cert.tEnts.size] do
      let locIds := bktRangeByTid.getD tid []
      if locIds.isEmpty then continue
      let te := cert.tEnts.getD tid default
      let mt := cert.mothers.getD te.mid default
      let L_t := mt.L + te.dL
      let pA ← VoronoiK3.applySparseDelta mt.p te.dp
      let lxA ← VoronoiK3.applySparseDelta mt.lx te.dlx
      let leA ← VoronoiK3.applySparseDelta mt.le te.dle
      let f1A ← VoronoiK3.applySparseDelta mt.f1 te.df1
      let f2A ← VoronoiK3.applySparseDelta mt.f2 te.df2
      let ilxA ← VoronoiK3.applySparseDelta mt.ilx te.dilx
      let ileA ← VoronoiK3.applySparseDelta mt.ile te.dile
      let ilamA ← VoronoiK3.applySparseDelta mt.ilam te.dilam
      if !allArray ilamA (0 ≤ ·) then none
      -- Collect ONLY used `fSpec` and `bSpec` ids for this `tid`
      let mut usedF : K2Map Nat Unit := K2Map.empty 512
      let mut usedB : K2Map Nat Unit := K2Map.empty 256
      for lid in locIds do
        let bb := builtAll.getD lid default
        usedF := usedF.insert bb.fSddX () |>.insert bb.fSddY ()
        for tr in bb.sec0Trans do
          for fi in tr.fs do usedF := usedF.insert fi ()
          for bi in tr.bs do usedB := usedB.insert bi ()
          for co in tr.cs do usedF := usedF.insert co.cutFaceIdx (); usedB := usedB.insert co.cutBndIdx ()
        for tr in bb.sec1Trans do
          for fi in tr.fs do usedF := usedF.insert fi ()
          for bi in tr.bs do usedB := usedB.insert bi ()
          for co in tr.cs do usedF := usedF.insert co.cutFaceIdx (); usedB := usedB.insert co.cutBndIdx ()
        for fx in bb.fansX do
          for fi in fx.fs do usedF := usedF.insert fi ()
          for bi in fx.bs do usedB := usedB.insert bi ()
          for co in fx.cs do usedF := usedF.insert co.cutFaceIdx (); usedB := usedB.insert co.cutBndIdx ()
        for fy in bb.fansY do
          for fi in fy.fs do usedF := usedF.insert fi ()
          for bi in fy.bs do usedB := usedB.insert bi ()
          for co in fy.cs do usedF := usedF.insert co.cutFaceIdx (); usedB := usedB.insert co.cutBndIdx ()
      -- Evaluate ALL used faces online via fast VoronoiK2 (with memo!)
      let mut fRemap : K2Map Nat Nat := K2Map.empty 512
      let mut faceBounds : Array Int := #[]
      for ent in usedF.buckets do
        if let some (fi, _) := ent then
          let fsp := st.fList.getD fi default
          let evalCorner (cn : Corner302) : Rat × Rat × Rat :=
            let p0 := mkRat (pA.getD ((vIdxMap.find? cn.v).getD 0) 0) denN
            let (lx0, le0) := match cn.ek with
              | some ek => if cn.sgn != 0 then
                  let ei := (eIdxMap.find? ek).getD 0
                  (mkRat (cn.sgn * lxA.getD ei 0) denN, mkRat (cn.sgn * leA.getD ei 0) denN)
                else (mkRat 0 1, mkRat 0 1)
              | none => (mkRat 0 1, mkRat 0 1)
            match cn.ie with
            | some ieOld =>
              let ii := (ieIdxMap.find? ieOld).getD 0
              let p1 := p0 - mkRat (ilamA.getD ii 0) denN
              if cn.ies != 0 then
                (p1, lx0 + mkRat (cn.ies * ilxA.getD ii 0) denN, le0 + mkRat (cn.ies * ileA.getD ii 0) denN)
              else (p1, lx0, le0)
            | none => (p0, lx0, le0)
          let (p0, lx0, le0) := evalCorner fsp.c0
          let (p1, lx1, le1) := evalCorner fsp.c1
          let (p2, lx2, le2) := evalCorner fsp.c2
          let (lx0', lx1', lx2') := fsp.gl.foldl (fun (a, b, c) (sl, gi, cf) =>
            let gq := mkRat (gamMeta.getD gi default).gInt denN
            let d := cf * gq
            if sl == 0 then (a + d, b, c) else if sl == 1 then (a, b + d, c) else (a, b, c + d)) (lx0, lx1, lx2)
          let (fk, cRat) := normFaceRat302 p0 lx0' le0 p1 lx1' le1 p2 lx2' le2
          let (hVal, memo') ← memo.getOrEvalFace fk tolOrd
          memo := memo'
          let shiftPi := upperPiRat cRat.num (Int.ofNat cRat.den)
          fRemap := fRemap.insert fi faceBounds.size
          faceBounds := faceBounds.push (hVal + shiftPi)
      -- Evaluate ALL used boundaries online via fast VoronoiK2 (with memo!)
      let mut bOrdRemap : K2Map Nat Nat := K2Map.empty 256
      let mut bCutRemap : K2Map Nat Nat := K2Map.empty 64
      let mut bndOrdBounds : Array Int := #[]
      let mut bndCutBounds : Array Int := #[]
      let L_f := mkRat L_t denN
      for ent in usedB.buckets do
        if let some (bId, _) := ent then
          let bsp := st.bList.getD bId default
          let sumG (xs : Array (Nat × Rat)) : Rat :=
            xs.foldl (fun a (gi, cf) => a + cf * mkRat (gamMeta.getD gi default).gInt denN) (mkRat 0 1)
          let sL := sumG bsp.gL
          let si := sumG bsp.gf1i
          let sj := sumG bsp.gf1j
          let L_eff := L_f + sL
          let f1i := mkRat (f1A.getD ((pIdxMap.find? bsp.ou).getD 0) 0) denN + si
          let f1j := mkRat (f1A.getD ((pIdxMap.find? bsp.ov).getD 0) 0) denN + sj
          let constM := (sj - si) * mFrac
          let piF := mkRat (pA.getD ((vIdxMap.find? bsp.ou).getD 0) 0) denN
          let pjF := mkRat (pA.getD ((vIdxMap.find? bsp.ov).getD 0) 0) denN
          let ei := (eIdxMap.find? bsp.ekOO).getD 0
          let lxF := mkRat (lxA.getD ei 0) denN
          let leF := mkRat (leA.getD ei 0) denN
          let f2i := mkRat (f2A.getD ((pIdxMap.find? bsp.ou).getD 0) 0) denN
          let f2j := mkRat (f2A.getD ((pIdxMap.find? bsp.ov).getD 0) 0) denN
          let cb := VoronoiK2.ratMin piF pjF
          let bk : BndKeyRat := ⟨L_eff + cb, piF - cb, pjF - cb, lxF, leF, f1i, f1j, f2i, f2j, bsp.isCut⟩
          let (bVal, memo') ← memo.getOrEvalBndRat hd.uNum hd.uDen bk tolOrd tolCut
          memo := memo'
          let val := bVal + upperPiRat (-cb.num) (Int.ofNat cb.den) + ceilRatS64 constM
          if bsp.isCut then
            bCutRemap := bCutRemap.insert bId bndCutBounds.size
            bndCutBounds := bndCutBounds.push val
          else
            bOrdRemap := bOrdRemap.insert bId bndOrdBounds.size
            bndOrdBounds := bndOrdBounds.push val
      -- Build & verify EVERY single active bucket via `VoronoiK3B.checkD2BucketDP`.
      let m2 := mFrac * mFrac
      let d2Cert : D2BundleCert := {
        nTarget := hd.nTarget, B := hd.B, K := hd.K, den := hd.den, eqDen := hd.eqDen
        gMaxCore := hd.gmc, gMaxTip := hd.gmt, gMinMax := hd.gmm
        allowC4 := hd.ac4, allowC6 := hd.ac6, e1Flag := hd.e1f != 0, flags := hd.flags
        exclBkts := cert.exclBkts, eq8Rows := cert.eq8Rows, gamEntries := cert.gamEntries
        motherTables := #[mt.p], tableEntries := #[⟨0, []⟩]
        faceBounds, bndOrdBounds, bndCutBounds, bucketDPs := #[]
      }
      let rmF (fi : Nat) := (fRemap.find? fi).getD 0
      let rmBO (bi : Nat) := (bOrdRemap.find? bi).getD 0
      let rmBC (bi : Nat) := (bCutRemap.find? bi).getD 0
      for lid in locIds do
        let bb := builtAll.getD lid default
        let basePSum := -2 * (pA.getD ((vIdxMap.find? bb.svX).getD 0) 0 + pA.getD ((vIdxMap.find? bb.svY).getD 0) 0 +
                              pA.getD ((vIdxMap.find? bb.d0).getD 0) 0 + pA.getD ((vIdxMap.find? bb.d1).getD 0) 0 + L_t)
        let b0Sum := (bktGams.getD bb.bi []).foldl (fun a gi =>
          let gm := gamMeta.getD gi default
          a + (mkRat (-4) 1) * m2 * gm.B0k * mkRat gm.gInt denN) (mkRat 0 1)
        let zeroNodes (nds : Array D2NdKey2) : Array D2NodeFlux :=
          nds.map fun nd => ⟨nd.eCur, nd.h3, #[0]⟩
        let zeroTrans (trs : Array D2RawTrans) : Array D2SectorTrans :=
          trs.map fun tr =>
            let lamS := tr.ies.foldl (fun a ei => a + ilamA.getD ((ieIdxMap.find? ei).getD 0) 0) 0
            let pvS := tr.svsP.foldl (fun a sv => a - 2 * pA.getD ((vIdxMap.find? sv).getD 0) 0) 0
            { src := tr.src, dst := tr.dst, blockKind := tr.bk
              faceIdxs := tr.fs.map rmF, bndIdxs := tr.bs.map rmBO
              cutOpts := tr.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
              piAngleNum := lamS + pvS, fluxDelta := #[0] }
        let fansX : Array D2EndpointFan :=
          if bb.joins.isEmpty then #[]
          else bb.fansX.map fun fx =>
            { faceIdxs := fx.fs.map rmF, bndIdxs := fx.bs.map rmBO
              cutOpts := fx.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
              fluxDelta := #[0] }
        let fansY : Array D2EndpointFan :=
          if bb.joins.isEmpty then #[]
          else bb.fansY.map fun fy =>
            { faceIdxs := fy.fs.map rmF, bndIdxs := fy.bs.map rmBO
              cutOpts := fy.cs.map fun c => ⟨rmF c.ordFaceIdx, rmBO c.ordBndIdx, rmF c.cutFaceIdx, rmBC c.cutBndIdx⟩
              fluxDelta := #[0] }
        let bktDP : D2BucketDP := {
          bucket := bb.bkt, eTot := bb.eTot, portGe3 := bb.portGe3, tableEntryId := 0
          baseFaceIdxs := #[rmF bb.fSddX, rmF bb.fSddY]
          basePiAngleNum := basePSum, baseB0Raw := ceilRatS64 b0Sum, baseFlux := #[0]
          sec0Nodes := zeroNodes bb.sec0Nodes, sec0Trans := zeroTrans bb.sec0Trans
          sec1Nodes := zeroNodes bb.sec1Nodes, sec1Trans := zeroTrans bb.sec1Trans
          fansX, fansY, joins := bb.joins
        }
        if !bb.joins.isEmpty && !checkD2BucketDP d2Cert bktDP then none
    some (enumB.size, cert.activeBkts.size, cert.eq8Rows.size, cert.gamEntries.size, cert.tEnts.size, memo)

@[noinline] def checkK302FullFromArray (data : Array Int) : Bool :=
  (checkK302FullWithMemo data (K2Memo.empty 8192 4096)).isSome

end VoronoiK3B


/-! ## Section 6: `VoronoiK5` — Hermitian Obstruction & Schur-RLT Checkers (Zero JSON) -/

namespace VoronoiK5

open IntStream
open VoronoiK2

/-- Integer radian quantization scale (`10^8` ticks per radian) for DBM bounds. -/
def angleScale : Int := 100000000
def arcStep : Int := 100000
def tauLo : Int := fdivPos (FixedIv.twoPi.lo * angleScale) S
def tauHi : Int := cdivPos (FixedIv.twoPi.hi * angleScale) S
def a0HiQ : Rat := mkRat 12990381056766579702 (10 ^ 19)

@[inline] def fixedLoQ (iv : FixedIv) : Rat := mkRat iv.lo S.toNat
@[inline] def fixedHiQ (iv : FixedIv) : Rat := mkRat iv.hi S.toNat

@[inline] def ratAbs (q : Rat) : Rat := if q < 0 then -q else q
@[inline] def ratOfInt (z : Int) : Rat := mkRat z 1
@[inline] def ratOfNat (n : Nat) : Rat := mkRat (Int.ofNat n) 1
@[inline] def ratDiv (a b : Rat) : Rat := a * b.inv
@[inline] def ratSq (q : Rat) : Rat := q * q

abbrev TriFace := Nat × Nat × Nat

structure DBMEdge where
  source : Nat
  target : Nat
  weight : Int
  deriving DecidableEq, Inhabited

def dbmEdgeFold (i j : Nat) : List DBMEdge → Int → Int
  | [], acc => acc
  | e :: es, acc =>
    dbmEdgeFold i j es (if e.source == i && e.target == j then min acc e.weight else acc)

@[inline] def dbmGet (top : Int) (M : Array (Array Int)) (i j : Nat) : Int :=
  (M.getD i #[]).getD j top

def dbmRelaxK (B : Nat) (top : Int) (M : Array (Array Int)) (k : Nat) : Array (Array Int) :=
  Array.ofFn fun i : Fin B =>
    let mik := dbmGet top M i.val k
    Array.ofFn fun j : Fin B =>
      min (dbmGet top M i.val j.val) (mik + dbmGet top M k j.val)

def dbmCloseAux (B : Nat) (top : Int) (k : Nat) (M : Array (Array Int)) : Array (Array Int) :=
  if k < B then dbmCloseAux B top (k + 1) (dbmRelaxK B top M k) else M
termination_by B - k

def closeDBM (B : Nat) (edges : List DBMEdge) : Array (Array Int) :=
  let top := 10 * angleScale
  let m0 := Array.ofFn fun i : Fin B =>
    Array.ofFn fun j : Fin B =>
      dbmEdgeFold i.val j.val edges (if i.val == j.val then 0 else top)
  dbmCloseAux B top 0 m0

def dbmInfeasible (B : Nat) (dbm : Array (Array Int)) : Bool :=
  let top := 10 * angleScale
  anyIdx B fun j => dbmGet top dbm j j < 0

/-- Pure-`Init` representation of Hermitian quadratic atoms (`tag`: 0=norm, 1=rod, 2=cross). -/
abbrev HTerm := Int × Nat × Nat × Nat × Nat
abbrev HTerms := List HTerm

@[inline] def mkHTerm (q : Rat) (tag a b : Nat) : HTerm :=
  (q.num, q.den, tag, a, b)

def scaleHTerms (c : Rat) (ts : HTerms) : HTerms :=
  ts.map fun (num, den, tag, a, b) =>
    let q := c * mkRat num den
    (q.num, q.den, tag, a, b)

/-! ### 6A. `HermitianCert` (mirrors `HermitianObstruction`) -/

structure DelCut where
  faceIdx : Nat
  center : Nat
  weight : Int
  deriving DecidableEq, Inhabited

structure AvorCut where
  anchor : Nat
  center : Nat
  weight : Int
  deriving DecidableEq, Inhabited

structure FootprintTangent where
  node : Nat
  owner : Nat
  hops : Nat
  t : Rat
  R : Rat
  weight : Int
  cFloor : Rat
  deriving DecidableEq, Inhabited

structure ArcRow where
  i : Nat
  j : Nat
  a : Int
  b : Int
  m : Int
  deriving DecidableEq, Inhabited

structure ArcFlow where
  i : Nat
  j : Nat
  weight : Int
  deriving DecidableEq, Inhabited

structure HermitianLeaf where
  den : Nat
  chordPrice : Rat
  ancRodW : Array Int
  faceRodW : Array Int
  ancDiag : Array Int
  muO : Int
  nuS : Int
  orientW : Array Int
  capWW : Array Int
  capCW : Array Int
  tangents : List FootprintTangent
  delCuts : List DelCut
  avorCuts : List AvorCut
  arcScale : Nat
  arcRows : List ArcRow
  arcFlows : List ArcFlow
  deriving DecidableEq, Inhabited

inductive HermitianTree where
  | empty
  | leaf (data : HermitianLeaf)
  | split (a b : Nat) (cut : Int) (left right : HermitianTree)
  deriving DecidableEq, Inhabited

structure HermitianCert where
  n : Nat
  B : Nat
  K : Nat
  d : Nat
  U : Rat
  capTurn : Rat
  faces : Array TriFace
  word : Array Nat
  k1Faces : Array TriFace
  isoShift : Nat
  isoMirror : Bool
  isoMap : Array Nat
  isoInv : Array Nat
  tree : HermitianTree
  deriving DecidableEq, Inhabited

def canonFace (f : TriFace) (mirror : Bool) : TriFace :=
  let (a, b, c) := if mirror then (f.1, f.2.2, f.2.1) else f
  if a ≤ b && a ≤ c then (a, b, c)
  else if b ≤ a && b ≤ c then (b, c, a)
  else (c, a, b)

def edgeCountIn (faces : List TriFace) (u v : Nat) : Nat :=
  faces.foldl (fun acc (a, b, c) =>
    acc + (if a == u && b == v then 1 else 0) +
      (if b == u && c == v then 1 else 0) +
      (if c == u && a == v then 1 else 0)) 0

def auditPlanarTriangulation (n B K : Nat) (faces : Array TriFace) : Bool :=
  let fl := faces.toList
  let iii := fl.filter fun (u, v, w) => B ≤ u && B ≤ v && B ≤ w
  3 ≤ B && B < n && 3 ≤ K && K < n - B &&
  faces.size == 2 * n - B - 2 &&
  fl.all (fun (u, v, w) => u < n && v < n && w < n && u != v && v != w && u != w) &&
  allIdx B (fun j =>
    let jn := (j + 1) % B
    edgeCountIn fl j jn == 1 && edgeCountIn fl jn j == 0) &&
  fl.all (fun (u, v, w) =>
    [(u, v), (v, w), (w, u)].all fun (a, b) =>
      let isBnd := a < B && b == (a + 1) % B
      if isBnd then edgeCountIn fl a b == 1 && edgeCountIn fl b a == 0
      else edgeCountIn fl a b == 1 && edgeCountIn fl b a == 1) &&
  allIdx K (fun i =>
    let u := B + i
    let v := B + (i + 1) % K
    edgeCountIn iii u v == 1 && edgeCountIn iii v u == 0) &&
  iii.all (fun (u, v, w) =>
    [(u, v), (v, w), (w, u)].all fun (a, b) =>
      let isSh := B ≤ a && a < B + K && b == B + (a - B + 1) % K
      if isSh then edgeCountIn iii a b == 1 && edgeCountIn iii b a == 0
      else edgeCountIn iii a b == 1 && edgeCountIn iii b a == 1)

def checkWordMatchesFaces (B K : Nat) (word : Array Nat) (faces : Array TriFace) : Bool :=
  word.size == K &&
  word.toList.sum == B &&
  allIdx K fun k =>
    let cnt := faces.toList.foldl (fun acc (u, v, w) =>
      let oCnt := (if u < B then 1 else 0) + (if v < B then 1 else 0) + (if w < B then 1 else 0)
      if oCnt == 2 && (u == B + k || v == B + k || w == B + k) then acc + 1 else acc) 0
    cnt == word.getD k 0

def checkK1FaceIso (n B : Nat) (k1Faces entryFaces : Array TriFace)
    (shift : Nat) (mirror : Bool) (isoMap isoInv : Array Nat) : Bool :=
  0 < B && B ≤ n &&
  isoMap.size == n && isoInv.size == n &&
  k1Faces.size == entryFaces.size &&
  allIdx n (fun i =>
    let y := isoMap.getD i n
    let x := isoInv.getD i n
    y < n && x < n && isoInv.getD y n == i && isoMap.getD x n == i) &&
  allIdx B (fun j =>
    let target := if mirror then (shift % B + B - j % B) % B else (shift + j) % B
    isoMap.getD j n == target) &&
  (let c2 := entryFaces.toList.map fun f => canonFace f mirror
   let c1m := k1Faces.toList.map fun (a, b, c) =>
     canonFace (isoMap.getD a n, isoMap.getD b n, isoMap.getD c n) false
   c1m.all (fun f => c2.contains f) && c2.all (fun f => c1m.contains f))

def unitRods (n B : Nat) (faces : Array TriFace) : List (Nat × Nat) :=
  let anc := (List.range B).flatMap fun j => [(j, B + j), (j, B + (j + 1) % B)]
  let fac := (List.range faces.size).flatMap fun fi =>
    let (u, v, w) := faces.getD fi (0, 0, 0)
    [(B + n + fi, B + u), (B + n + fi, B + v), (B + n + fi, B + w)]
  anc ++ fac

def relaxHopStep (rods : List (Nat × Nat)) (dist : Array Nat) : Array Nat :=
  rods.foldl (fun d (u, v) =>
    let du := d.getD u 99
    let dv := d.getD v 99
    let d1 := if du + 1 < dv then d.set! v (du + 1) else d
    let du1 := d1.getD u 99
    let dv1 := d1.getD v 99
    if dv1 + 1 < du1 then d1.set! u (dv1 + 1) else d1) dist

def computeHopDists (nNodes src maxHops : Nat) (rods : List (Nat × Nat)) : Array Nat :=
  let init := (Array.replicate nNodes 99).set! src 0
  (List.range maxHops).foldl (fun d _ => relaxHopStep rods d) init

def chordCapInt (U : Rat) (m : Nat) : Option Int :=
  match FixedIv.asin (FixedIv.ofRat (ratOfNat m * U * mkRat 1 2)) with
  | none => none
  | some iv => some (cdivPos (2 * iv.hi * angleScale) S)

def anchorPathEdges (nNodes B : Nat) (U : Rat) (capRadInt : Int)
    (rods : List (Nat × Nat)) : List DBMEdge :=
  (List.range B).flatMap fun j =>
    let dist := computeHopDists nNodes j 8 rods
    (List.range B).flatMap fun k =>
      if j < k then
        let m := dist.getD k 99
        if 1 ≤ m && m ≤ 8 then
          match chordCapInt U m with
          | none => []
          | some bnd =>
            let fwd := if Int.ofNat (k - j) * capRadInt + bnd < tauLo then [⟨j, k, bnd⟩] else []
            let bwd := if Int.ofNat (B - (k - j)) * capRadInt + bnd < tauLo then [⟨k, j, bnd - tauLo⟩] else []
            fwd ++ bwd
        else []
      else []

def baseDBMEdges (nNodes B : Nat) (U : Rat) (capRadInt : Int)
    (rods : List (Nat × Nat)) : List DBMEdge :=
  let adj := (List.range (B - 1)).flatMap fun j => [⟨j, j + 1, capRadInt⟩, ⟨j + 1, j, 0⟩]
  let wrap : List DBMEdge := if 0 < B then [⟨B - 1, 0, capRadInt - tauLo⟩, ⟨0, B - 1, tauHi⟩] else []
  adj ++ wrap ++ anchorPathEdges nNodes B U capRadInt rods

def buildTrigTableAux (stepRad : FixedIv) (rem : Nat) (curC curS : FixedIv)
    (acc : Array (Int × Int × Int × Int)) : Array (Int × Int × Int × Int) :=
  match rem with
  | 0 => acc
  | r + 1 =>
    let co := FixedIv.cos stepRad
    let sn := FixedIv.sin stepRad
    let nextC := FixedIv.sub (FixedIv.mul curC co) (FixedIv.mul curS sn)
    let nextS := FixedIv.add (FixedIv.mul curC sn) (FixedIv.mul curS co)
    buildTrigTableAux stepRad r nextC nextS (acc.push (curC.lo, curC.hi, curS.lo, curS.hi))

def buildTrigTable (hiMax : Int) : Array (Int × Int × Int × Int) :=
  let stepRad := FixedIv.ofFrac arcStep angleScale
  let nPts := (hiMax / arcStep).toNat + 3
  buildTrigTableAux stepRad nPts FixedIv.one FixedIv.zero (Array.emptyWithCapacity nPts)

def lowerArcTermTbl (tbl : Array (Int × Int × Int × Int)) (a b m lo hi : Int) : Rat :=
  let trigScale : Int := S
  let atPt (j : Nat) : Int :=
    let (clo, chi, slo, shi) := tbl.getD j (-S, S, -S, S)
    let cv := if 0 ≤ a then clo else chi
    let sv := if 0 ≤ b then slo else shi
    a * cv + b * sv + fdivPos (-(m * Int.ofNat j * arcStep * trigScale)) angleScale
  let interp (x : Int) : Int :=
    let k := (x / arcStep).toNat
    let t := x - Int.ofNat k * arcStep
    fdivPos ((arcStep - t) * atPt k + t * atPt (k + 1)) arcStep
  let err : Int := cdivPos ((Int.ofNat (a.natAbs + b.natAbs)) * arcStep * arcStep * trigScale) (8 * angleScale * angleScale)
  let lv := interp lo - err
  let rv := interp hi - err
  let j0 := ((lo + arcStep - 1) / arcStep).toNat
  let j1 := (hi / arcStep).toNat
  let res :=
    if hi - lo < 3 * angleScale &&
       0 < min (lv + fdivPos (m * lo * trigScale) angleScale) (rv + fdivPos (m * hi * trigScale) angleScale) then
      min lv rv
    else
      (List.range (if j0 ≤ j1 then j1 - j0 + 1 else 0)).foldl
        (fun acc dj => min acc (atPt (j0 + dj) - err)) (min lv rv)
  mkRat res trigScale.toNat

def evalArcPoint (a b m xInt : Int) : FixedIv :=
  let t := FixedIv.ofFrac xInt angleScale
  let c := FixedIv.cos t
  let s := FixedIv.sin t
  FixedIv.sub (FixedIv.add (FixedIv.scaleInt a c) (FixedIv.scaleInt b s)) (FixedIv.scaleInt m t)

def minArcGridAux (a b m hi : Int) : Nat → Int → Int → Int
  | 0, _, acc => min acc (evalArcPoint a b m hi).lo
  | fuel + 1, cur, acc =>
    let acc' := min acc (evalArcPoint a b m cur).lo
    if hi ≤ cur then acc'
    else minArcGridAux a b m hi fuel (min hi (cur + arcStep)) acc'

def lowerArcTermQ (a b m lo hi : Int) : Rat :=
  let steps := if hi ≤ lo then 1 else ((hi - lo) / arcStep).toNat + 2
  let minLo := minArcGridAux a b m hi steps lo (evalArcPoint a b m lo).lo
  let M : Rat := ratOfNat (a.natAbs + b.natAbs)
  let h : Rat := mkRat arcStep angleScale.toNat
  mkRat minLo S.toNat - M * h * h * mkRat 1 8

def angularFormCredit (B : Nat) (dbm : Array (Array Int))
    (rows : List ArcRow) (flows : List ArcFlow) : Option Rat :=
  if dbmInfeasible B dbm then none
  else
    let top := 10 * angleScale
    let okRows := rows.all fun r => r.i < r.j && r.j < B
    let okFlows := flows.all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight
    if !(okRows && okFlows) then none
    else
      let tbl := if rows.isEmpty then #[] else buildTrigTable tauHi
      let rowCred := rows.foldl (fun acc r =>
        let lo := -dbmGet top dbm r.j r.i
        let hiB := dbmGet top dbm r.i r.j
        let term :=
          if 0 ≤ lo && lo ≤ hiB && hiB ≤ tauHi then lowerArcTermTbl tbl r.a r.b r.m lo hiB
          else lowerArcTermQ r.a r.b r.m lo hiB
        acc + term) (mkRat 0 1)
      let flowCred := flows.foldl (fun acc fl =>
        let u := dbmGet top dbm fl.i fl.j
        acc - mkRat (fl.weight * u) angleScale.toNat) (mkRat 0 1)
      let gradSum := (List.range B).foldl (fun acc k =>
        if k == 0 then acc
        else
          let gk :=
            rows.foldl (fun g r => g + (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)) 0 +
            flows.foldl (fun g fl => g + (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)) 0
          acc + min 0 gk) (0 : Int)
      some (rowCred + flowCred + mkRat (tauHi * gradSum) angleScale.toNat)

def areaLowerQ (capTurn : Rat) : Option Rat :=
  if mkRat 0 1 < capTurn && capTurn < mkRat 1 2 then
    let k : Nat := capTurn.den / capTurn.num.toNat
    let rem : Rat := mkRat 1 1 - ratOfNat k * capTurn
    if mkRat 0 1 ≤ rem && rem ≤ capTurn then
      let sCap := FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat capTurn))
      let sRem := FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat rem))
      some ((ratOfNat k * fixedLoQ sCap + fixedLoQ sRem) * mkRat 1 2)
    else none
  else none

def convexWindingLowerQ (B : Nat) (capTurn chordPrice : Rat) : Option Rat :=
  if 3 ≤ B && mkRat 1 B ≤ capTurn && capTurn < mkRat 1 4 && mkRat 0 1 < chordPrice then
    let capRad := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat capTurn)
    let cCap := FixedIv.cos capRad
    let sCap := FixedIv.sin capRad
    if 0 < cCap.lo && fixedHiQ sCap ≤ chordPrice * fixedLoQ cCap then
      let avgRad := FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 1 (Int.ofNat B))
      let sAvg := FixedIv.sin avgRad
      let cAvg := FixedIv.cos avgRad
      some (ratOfNat B * mkRat 1 2 * (fixedLoQ sAvg + chordPrice * (mkRat 1 1 - fixedHiQ cAvg)))
    else none
  else none

def targetLowerQ (B : Nat) (capTurn chordPrice : Rat) : Option Rat :=
  if chordPrice == mkRat 0 1 then areaLowerQ capTurn
  else if mkRat 0 1 < chordPrice then convexWindingLowerQ B capTurn chordPrice
  else none

def cycleAreaTerms (N : Nat) (q : Rat) (cyc : List Nat) : HTerms :=
  if q == mkRat 0 1 || cyc.length < 2 then []
  else
    let m := cyc.length
    (List.range m).filterMap fun idx =>
      match cyc[idx]?, cyc[(idx + 1) % m]? with
      | some u, some v =>
        if u < N && v < N then some (mkHTerm (q * mkRat 1 2) 2 u v) else none
      | _, _ => none

def tangentParams (U : Rat) (tg : FootprintTangent) : Rat × Rat :=
  let Q := U.inv
  let aT := Q * Q + mkRat 1 1 - Q * (tg.t + tg.t.inv)
  let bT := Q * (tg.t + Q * Q * tg.t.inv - ratOfInt 2 * Q)
  let h : Rat := ratOfNat tg.hops
  let kFac := mkRat 1 1 - ratDiv h tg.R
  (kFac * aT + h * h - h * tg.R, U * U * kFac * bT * mkRat 1 4)

def buildLeafTerms (n B K : Nat) (faces : Array TriFace) (leaf : HermitianLeaf) : HTerms :=
  let N := B + n + faces.size
  let dQ : Rat := ratOfNat leaf.den
  let sQ : Rat := ratOfNat leaf.arcScale
  let ancRods : HTerms := (List.range B).flatMap fun j =>
    let w0 := ratDiv (ratOfInt (leaf.ancRodW.getD (2 * j) 0)) dQ
    let w1 := ratDiv (ratOfInt (leaf.ancRodW.getD (2 * j + 1) 0)) dQ
    let t0 := if j < N && B + j < N && w0 != mkRat 0 1 then [mkHTerm w0 1 j (B + j)] else []
    let t1 := if j < N && B + (j + 1) % B < N && w1 != mkRat 0 1 then [mkHTerm w1 1 j (B + (j + 1) % B)] else []
    t0 ++ t1
  let faceRods : HTerms := (List.range faces.size).flatMap fun fi =>
    let (u, v, w) := faces.getD fi (0, 0, 0)
    let wf := B + n + fi
    let mkR (wtInt : Int) (c : Nat) : HTerms :=
      let wt := ratDiv (ratOfInt wtInt) dQ
      if wf < N && B + c < N && wt != mkRat 0 1 then [mkHTerm wt 1 wf (B + c)] else []
    mkR (leaf.faceRodW.getD (3 * fi) 0) u ++
    mkR (leaf.faceRodW.getD (3 * fi + 1) 0) v ++
    mkR (leaf.faceRodW.getD (3 * fi + 2) 0) w
  let ancDiags : HTerms := (List.range B).filterMap fun j =>
    let wd := ratDiv (ratOfInt (leaf.ancDiag.getD j 0)) dQ
    if j < N && wd != mkRat 0 1 then some (mkHTerm wd 0 j 0) else none
  let areaA := cycleAreaTerms N (mkRat (-1) 1) (List.range B)
  let areaO := cycleAreaTerms N (ratDiv (ratOfInt leaf.muO) dQ) ((List.range B).map (B + ·))
  let areaS := cycleAreaTerms N (ratDiv (ratOfInt leaf.nuS) dQ) ((List.range K).map (B + B + ·))
  let orientT : HTerms :=
    if leaf.orientW.isEmpty then []
    else (List.range faces.size).flatMap fun fi =>
      let wo := ratDiv (ratOfInt (leaf.orientW.getD fi 0)) dQ
      let (u, v, w) := faces.getD fi (0, 0, 0)
      cycleAreaTerms N (-wo) [B + u, B + v, B + w]
  let chordT : HTerms :=
    if leaf.chordPrice == mkRat 0 1 then []
    else (List.range B).filterMap fun j =>
      let jn := (j + 1) % B
      if j < N && jn < N then some (mkHTerm (-(leaf.chordPrice * mkRat 1 4)) 1 j jn) else none
  let arcT : HTerms := leaf.arcRows.flatMap fun r =>
    let aq := ratDiv (ratOfInt r.a) sQ
    let bq := ratDiv (ratOfInt r.b) sQ
    if r.i < N && r.j < N then
      [mkHTerm (-(aq * mkRat 1 2)) 0 r.i 0,
       mkHTerm (-(aq * mkRat 1 2)) 0 r.j 0,
       mkHTerm (aq * mkRat 1 2) 1 r.i r.j,
       mkHTerm (-bq) 2 r.i r.j]
    else []
  let capWT : HTerms :=
    if leaf.capWW.isEmpty then []
    else (List.range faces.size).filterMap fun fi =>
      let wv := ratDiv (ratOfInt (leaf.capWW.getD fi 0)) dQ
      if B + n + fi < N && wv != mkRat 0 1 then some (mkHTerm wv 0 (B + n + fi) 0) else none
  let capCT : HTerms :=
    if leaf.capCW.isEmpty then []
    else (List.range n).filterMap fun vi =>
      let wv := ratDiv (ratOfInt (leaf.capCW.getD vi 0)) dQ
      if B + vi < N && wv != mkRat 0 1 then some (mkHTerm wv 0 (B + vi) 0) else none
  let tangT : HTerms := leaf.tangents.flatMap fun tg =>
    if tg.weight == (0 : Int) then []
    else
      let wq := ratDiv (ratOfInt tg.weight) dQ
      let aPrev := (tg.owner + B - 1) % B
      let tN := if tg.node < N then [mkHTerm (-wq) 0 tg.node 0] else []
      let tC := if aPrev < N && tg.owner < N then [mkHTerm (wq * tg.cFloor) 1 aPrev tg.owner] else []
      tN ++ tC
  let delT : HTerms := leaf.delCuts.flatMap fun dc =>
    if dc.weight == (0 : Int) then []
    else
      let wq := ratDiv (ratOfInt dc.weight) dQ
      let (u, v, w) := faces.getD dc.faceIdx (0, 0, 0)
      let wf := B + n + dc.faceIdx
      let mkR (wt : Rat) (c : Nat) : HTerms :=
        if wf < N && B + c < N then [mkHTerm wt 1 wf (B + c)] else []
      mkR (wq * mkRat 1 3) u ++ mkR (wq * mkRat 1 3) v ++ mkR (wq * mkRat 1 3) w ++ mkR (-wq) dc.center
  let avorT : HTerms := leaf.avorCuts.flatMap fun ac =>
    if ac.weight == (0 : Int) then []
    else
      let wq := ratDiv (ratOfInt ac.weight) dQ
      let o0 := ac.anchor
      let o1 := (ac.anchor + 1) % B
      let mkR (wt : Rat) (c : Nat) : HTerms :=
        if ac.anchor < N && B + c < N then [mkHTerm wt 1 ac.anchor (B + c)] else []
      mkR (wq * mkRat 1 2) o0 ++ mkR (wq * mkRat 1 2) o1 ++ mkR (-wq) ac.center
  ancRods ++ faceRods ++ ancDiags ++ areaA ++ areaO ++ areaS ++
    orientT ++ chordT ++ arcT ++ capWT ++ capCT ++ tangT ++ delT ++ avorT

def checkLeafGuard (n B : Nat) (U : Rat) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (leaf : HermitianLeaf) : Bool :=
  let Fcnt := faces.size
  let N := B + n + Fcnt
  let okSizes :=
    0 < leaf.den && 0 < leaf.arcScale && mkRat 0 1 ≤ leaf.chordPrice &&
    leaf.ancRodW.size == 2 * B && leaf.faceRodW.size == 3 * Fcnt &&
    leaf.ancDiag.size == B && 0 ≤ leaf.muO && 0 ≤ leaf.nuS &&
    (leaf.orientW.isEmpty || (leaf.orientW.size == Fcnt && allArray leaf.orientW (0 ≤ ·))) &&
    (leaf.capWW.isEmpty || (leaf.capWW.size == Fcnt && allArray leaf.capWW (0 ≤ ·))) &&
    (leaf.capCW.isEmpty || (leaf.capCW.size == n && allArray leaf.capCW (0 ≤ ·)))
  let okAncSums := allIdx B fun j =>
    0 ≤ leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0
  let okFaceSums := allIdx Fcnt fun fi =>
    0 ≤ leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
      leaf.faceRodW.getD (3 * fi + 2) 0
  let okDel := leaf.delCuts.all fun dc =>
    dc.faceIdx < Fcnt && dc.center < n && 0 ≤ dc.weight &&
    (let (u, v, w) := faces.getD dc.faceIdx (0, 0, 0)
     dc.center != u && dc.center != v && dc.center != w)
  let okAvor := leaf.avorCuts.all fun ac =>
    ac.anchor < B && ac.center < n && 0 ≤ ac.weight &&
    ac.center != ac.anchor && ac.center != (ac.anchor + 1) % B
  let okTang := leaf.tangents.all fun tg =>
    B ≤ tg.node && tg.node < N && tg.owner < B && tg.hops ≤ 3 && 0 ≤ tg.weight &&
    mkRat 0 1 < tg.t && ratOfNat tg.hops < tg.R &&
    (let (_, cH) := tangentParams U tg
     mkRat 0 1 ≤ tg.cFloor && tg.cFloor ≤ cH &&
     (computeHopDists N (B + tg.owner) tg.hops rods).getD tg.node 99 ≤ tg.hops)
  okSizes && okAncSums && okFaceSums && okDel && okAvor && okTang

def checkHermitianLeaf (checkTermsFn : Nat → List HTerm → Bool)
    (n B K : Nat) (U capTurn : Rat) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (dbm : Array (Array Int)) (leaf : HermitianLeaf) : Bool :=
  let Fcnt := faces.size
  let N := B + n + Fcnt
  if !checkLeafGuard n B U faces rods leaf then false
  else
    match targetLowerQ B capTurn leaf.chordPrice,
          angularFormCredit B dbm leaf.arcRows leaf.arcFlows with
    | some targetLo, some arcCred =>
      let dQ : Rat := ratOfNat leaf.den
      let sQ : Rat := ratOfNat leaf.arcScale
      let rodSum : Int :=
        (List.range B).foldl (fun acc j =>
          acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 +
        (List.range Fcnt).foldl (fun acc fi =>
          acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
            leaf.faceRodW.getD (3 * fi + 2) 0) 0
      let FT : Nat := 2 * n - B - 2
      let FH : Nat := 2 * (n - B) - K - 2
      let areaBudget : Rat :=
        ratOfInt leaf.muO * (ratOfNat FT * a0HiQ) + ratOfInt leaf.nuS * (ratOfNat FH * a0HiQ)
      let capWSum : Int := leaf.capWW.toList.sum
      let capCSum : Int := leaf.capCW.toList.sum
      let ancDiagSum : Int := leaf.ancDiag.toList.sum
      let tangDebit : Rat := leaf.tangents.foldl (fun acc tg =>
        let (aH, _) := tangentParams U tg
        acc + ratOfInt tg.weight * aH) (mkRat 0 1)
      let r2Coeff : Rat := ratOfInt rodSum + areaBudget - ratOfInt capCSum
      let upper : Rat :=
        ratDiv (U * U * (r2Coeff - tangDebit) + ratOfInt (capWSum + capCSum + ancDiagSum)) dQ -
          ratDiv arcCred sQ
      mkRat 0 1 ≤ r2Coeff && upper < targetLo &&
        checkTermsFn N (buildLeafTerms n B K faces leaf)
    | _, _ => false

def checkHermitianTree (checkTermsFn : Nat → List HTerm → Bool)
    (n B K : Nat) (U capTurn : Rat) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (edges : List DBMEdge) : HermitianTree → Bool
  | .empty => dbmInfeasible B (closeDBM B edges)
  | .leaf data =>
    let dbm := closeDBM B edges
    if dbmInfeasible B dbm then true
    else checkHermitianLeaf checkTermsFn n B K U capTurn faces rods dbm data
  | .split a b cut left right =>
    let dbm := closeDBM B edges
    if dbmInfeasible B dbm then true
    else
      a < B && b < B && a != b &&
      checkHermitianTree checkTermsFn n B K U capTurn faces rods (⟨a, b, cut⟩ :: edges) left &&
      checkHermitianTree checkTermsFn n B K U capTurn faces rods (⟨b, a, -cut⟩ :: edges) right

def checkHermitianHeaderGuard (cert : HermitianCert) : Bool :=
  let capSinLo := (FixedIv.sin (FixedIv.mul FixedIv.pi (FixedIv.ofRat cert.capTurn))).lo
  let uIv := FixedIv.ofRat cert.U
  cert.n == cert.B + cert.K + cert.d &&
  mkRat 0 1 < cert.U && cert.U < mkRat 1 2 &&
  mkRat 0 1 < cert.capTurn && cert.capTurn < mkRat 1 2 &&
  uIv.hi < capSinLo &&
  auditPlanarTriangulation cert.n cert.B cert.K cert.faces &&
  checkWordMatchesFaces cert.B cert.K cert.word cert.faces &&
  checkK1FaceIso cert.n cert.B cert.k1Faces cert.faces
    cert.isoShift cert.isoMirror cert.isoMap cert.isoInv

@[noinline] def checkHermitianCert (checkTermsFn : Nat → List HTerm → Bool)
    (cert : HermitianCert) : Bool :=
  let N := cert.B + cert.n + cert.faces.size
  if !checkHermitianHeaderGuard cert then false
  else
    match FixedIv.asin (FixedIv.ofRat cert.U) with
    | none => false
    | some aIv =>
      let capRadInt := cdivPos (2 * aIv.hi * angleScale) S
      let rods := unitRods cert.n cert.B cert.faces
      let baseEdges := baseDBMEdges N cert.B cert.U capRadInt rods
      checkHermitianTree checkTermsFn cert.n cert.B cert.K cert.U cert.capTurn cert.faces rods baseEdges cert.tree

/-! ### 6B. `SchurRLTCert` (mirrors `SchurRLT`) -/

structure DihedralElem where
  reverse : Bool
  param : Nat
  deriving DecidableEq, Inhabited

structure RLTTriple where
  a : Nat
  b : Nat
  weight : Int
  deriving DecidableEq, Inhabited

inductive CurvatureMode where
  | signedTangent
  | eq20
  deriving DecidableEq, Inhabited

structure RLTLeaf where
  mode : CurvatureMode
  u0Nums : Array Int
  u0Den : Int
  rltDen : Int
  rltTriples : List RLTTriple
  qScale : Int
  deriving DecidableEq, Inhabited

inductive HyperplaneTree where
  | leaf (data : RLTLeaf)
  | split (v : Array Int) (tNum : Int) (tDen : Int) (left right : HyperplaneTree)
  deriving DecidableEq, Inhabited

structure SchurRLTCert where
  n : Nat
  B : Nat
  K : Nat
  U : Rat
  H : Rat
  faces : Array TriFace
  denY : Nat
  denK : Nat
  privMargin : Rat
  ancRodW : Array Int
  faceRodW : Array Int
  kTri : Array Int
  symGroup : List DihedralElem
  symC0 : Array Int
  tree : HyperplaneTree
  deriving DecidableEq, Inhabited

def triIndex (B j k : Nat) : Nat :=
  let a := min j k
  let b := max j k
  a * B - a * (a - 1) / 2 + (b - a)

@[inline] def kEntryInt (B : Nat) (kTri : Array Int) (j k : Nat) : Int :=
  kTri.getD (triIndex B j k) 0

@[inline] def kEntryQ (B denK : Nat) (kTri : Array Int) (j k : Nat) : Rat :=
  mkRat (kEntryInt B kTri j k) denK

def anchorPermNat (B : Nat) (g : DihedralElem) (j : Nat) : Nat :=
  if g.reverse then (g.param % B + B - j) % B else (j + g.param) % B

def stepPermNat (B : Nat) (g : DihedralElem) (j : Nat) : Nat :=
  if g.reverse then (g.param % B + 2 * B - j - 1) % B else (j + g.param) % B

def buildQTerms (cert : SchurRLTCert) : HTerms :=
  let N := cert.B + (cert.n + cert.faces.size)
  let dY : Rat := ratOfNat cert.denY
  let ancRods : HTerms := (List.range cert.B).flatMap fun j =>
    let w0 := ratDiv (ratOfInt (cert.ancRodW.getD (2 * j) 0)) dY
    let w1 := ratDiv (ratOfInt (cert.ancRodW.getD (2 * j + 1) 0)) dY
    let t0 := if j < N && cert.B + j < N && w0 != mkRat 0 1 then [mkHTerm w0 1 j (cert.B + j)] else []
    let t1 := if j < N && cert.B + (j + 1) % cert.B < N && w1 != mkRat 0 1 then [mkHTerm w1 1 j (cert.B + (j + 1) % cert.B)] else []
    t0 ++ t1
  let faceRods : HTerms := (List.range cert.faces.size).flatMap fun fi =>
    let (u, v, w) := cert.faces.getD fi (0, 0, 0)
    let wf := cert.B + cert.n + fi
    let mkR (wtInt : Int) (c : Nat) : HTerms :=
      let wt := ratDiv (ratOfInt wtInt) dY
      if wf < N && cert.B + c < N && wt != mkRat 0 1 then [mkHTerm wt 1 wf (cert.B + c)] else []
    mkR (cert.faceRodW.getD (3 * fi) 0) u ++
    mkR (cert.faceRodW.getD (3 * fi + 1) 0) v ++
    mkR (cert.faceRodW.getD (3 * fi + 2) 0) w
  ancRods ++ faceRods

def buildKTerms (B denK : Nat) (kTri : Array Int) : HTerms :=
  let diagT : HTerms := (List.range B).filterMap fun j =>
    let rowSum : Rat := (List.range B).foldl (fun acc k => acc + kEntryQ B denK kTri j k) (mkRat 0 1)
    if rowSum == mkRat 0 1 then none else some (mkHTerm rowSum 0 j 0)
  let offT : HTerms := (List.range B).flatMap fun j =>
    (List.range B).filterMap fun k =>
      if j < k then
        let kij := kEntryQ B denK kTri j k
        if kij == mkRat 0 1 then none else some (mkHTerm (-kij) 1 j k)
      else none
  diagT ++ offT

def checkSchurBlock (checkTermsFn : Nat → List HTerm → Bool) (cert : SchurRLTCert) : Bool :=
  let N := cert.B + (cert.n + cert.faces.size)
  let priv : HTerms := (List.range (cert.n + cert.faces.size)).map fun i =>
    mkHTerm cert.privMargin 0 (cert.B + i) 0
  mkRat 0 1 < cert.privMargin &&
    checkTermsFn N (buildQTerms cert ++ scaleHTerms (mkRat (-1) 1) (buildKTerms cert.B cert.denK cert.kTri ++ priv))

def checkDihedralGroup (B : Nat) (kTri : Array Int) (symGroup : List DihedralElem)
    (symC0 : Array Int) : Option (List (Array Rat)) :=
  if B == 0 then none
  else if symGroup.isEmpty then
    if symC0.isEmpty then some [] else none
  else if symC0.size != B then none
  else
    let okParams := symGroup.all fun g => g.param < B
    let okKInv := symGroup.all fun g =>
      allIdx B fun j =>
        allIdx B fun k =>
          kEntryInt B kTri (anchorPermNat B g j) (anchorPermNat B g k) == kEntryInt B kTri j k
    let vecs := symGroup.map fun g => (List.range B).map (stepPermNat B g)
    let idVec := List.range B
    let okClosed := symGroup.all fun g1 =>
      symGroup.all fun g2 =>
        vecs.contains ((List.range B).map fun j => stepPermNat B g1 (stepPermNat B g2 j))
    if okParams && okKInv && vecs.contains idVec && okClosed then
      some <| symGroup.map fun g =>
        Array.ofFn fun i : Fin B =>
          let c0i := ratOfInt (symC0.getD i.val 0)
          match (List.range B).find? fun j => stepPermNat B g j == i.val with
          | some j => c0i - ratOfInt (symC0.getD j 0)
          | none => c0i
    else none

def qCosQuotientIv (alpha xi : Rat) : Option FixedIv :=
  let diff := xi - alpha
  let aIv := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)
  if ratAbs diff ≤ mkRat 1 1000 then
    let h := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat diff)
    let h2 := FixedIv.mul h h
    let h3 := FixedIv.mul h2 h
    let h4 := FixedIv.mul h3 h
    let h5 := FixedIv.mul h4 h
    let ca := FixedIv.cos aIv
    let sa := FixedIv.sin aIv
    let val :=
      FixedIv.add (FixedIv.neg ca)
        (FixedIv.add (FixedIv.mul (FixedIv.divPosInt sa 3) h)
          (FixedIv.add (FixedIv.mul (FixedIv.divPosInt ca 12) h2)
            (FixedIv.add (FixedIv.mul (FixedIv.divPosInt (FixedIv.neg sa) 60) h3)
              (FixedIv.add (FixedIv.mul (FixedIv.divPosInt (FixedIv.neg ca) 360) h4)
                (FixedIv.mul (FixedIv.divPosInt sa 2520) h5)))))
    let hAbsUb : Rat := ratOfInt 7 * ratAbs diff
    let h2u := hAbsUb * hAbsUb
    let remUb : Rat := mkRat 4 40320 * (h2u * h2u * h2u)
    let remIv := FixedIv.ofRat remUb
    some (FixedIv.add val ⟨-remIv.hi, remIv.hi⟩)
  else
    let xIv := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xi)
    let h := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat diff)
    let num := FixedIv.scaleInt 2
      (FixedIv.add (FixedIv.sub (FixedIv.cos xIv) (FixedIv.cos aIv))
        (FixedIv.mul h (FixedIv.sin aIv)))
    FixedIv.div num (FixedIv.sq h)

def pairCurvatureLowerQ (mode : CurvatureMode) (w alpha xiLo xiHi : Rat) : Option Rat :=
  if !(mkRat 0 1 ≤ xiLo && xiLo ≤ alpha && alpha ≤ xiHi && xiHi ≤ mkRat 1 1) then none
  else if w == mkRat 0 1 then some (mkRat 0 1)
  else
    match mode with
    | .signedTangent =>
      let cLo :=
        if xiHi ≤ mkRat 1 2 then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi)))
        else if mkRat 1 2 ≤ xiLo then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo)))
        else mkRat (-1) 1
      let cHi := max
        (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo))))
        (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi))))
      let k := -(w * mkRat 1 2)
      let m := if mkRat 0 1 ≤ k then k * cLo else k * cHi
      some (ratOfInt 2 * m)
    | .eq20 =>
      if w < mkRat 0 1 then
        let xiStar := min (max (mkRat 1 1 - alpha) xiLo) xiHi
        match qCosQuotientIv alpha xiStar with
        | none => none
        | some qIv => some (w * fixedHiQ qIv)
      else
        match qCosQuotientIv alpha xiLo, qCosQuotientIv alpha xiHi with
        | some qLo, some qHi => some (w * fixedLoQ ⟨min qLo.lo qHi.lo, max qLo.hi qHi.hi⟩)
        | _, _ => none

def leafLinVecs (B : Nat) (H : Rat) (extraCuts : List (Array Rat)) : Array (Array Rat) :=
  let v1 : List (Array Rat) := (List.range B).map fun i =>
    Array.ofFn fun j : Fin B => if j.val == i then mkRat 1 1 else mkRat 0 1
  let v2 : List (Array Rat) := (List.range B).map fun i =>
    Array.ofFn fun j : Fin B => if j.val == i then H - mkRat 1 1 else H
  (v1 ++ v2 ++ extraCuts).toArray

def buildRLTMat (B : Nat) (linVecs : Array (Array Rat)) (rltDen : Int)
    (triples : List RLTTriple) : Array (Array Rat) :=
  let dQ := ratOfInt rltDen
  let init := Array.replicate B (Array.replicate B (mkRat 0 1))
  triples.foldl (fun mat tr =>
    if tr.weight == 0 then mat
    else
      let wf := ratDiv (ratOfInt tr.weight) dQ
      let halfW := wf * mkRat 1 2
      let la := linVecs.getD tr.a #[]
      let lb := linVecs.getD tr.b #[]
      Array.ofFn fun i : Fin B =>
        let row := mat.getD i.val #[]
        let lai := la.getD i.val (mkRat 0 1)
        let lbi := lb.getD i.val (mkRat 0 1)
        Array.ofFn fun j : Fin B =>
          row.getD j.val (mkRat 0 1) +
            halfW * (lai * lb.getD j.val (mkRat 0 1) + lbi * la.getD j.val (mkRat 0 1))) init

def buildGRawMat (B : Nat) (pList : List (Nat × Nat × Rat × Rat × Rat)) : Array (Array Rat) :=
  let init := Array.replicate B (Array.replicate B (mkRat 0 1))
  pList.foldl (fun mat (ja, ka, _, _, cLo) =>
    Array.ofFn fun i : Fin B =>
      let row := mat.getD i.val #[]
      if ja ≤ i.val && i.val < ka then
        Array.ofFn fun j : Fin B =>
          if ja ≤ j.val && j.val < ka then row.getD j.val (mkRat 0 1) + cLo
          else row.getD j.val (mkRat 0 1)
      else row) init

def checkRLTLeaf (checkSymFn : Nat → Array (Array Int) → Bool)
    (B denK : Nat) (kTri : Array Int) (H rhsTarget : Rat)
    (extraCuts : List (Array Rat)) (leaf : RLTLeaf) : Bool :=
  if !(0 < leaf.u0Den && 0 < leaf.rltDen && 0 < leaf.qScale && leaf.u0Nums.size == B) then false
  else
    let okU0 := allArray leaf.u0Nums (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den
    let u0 : Array Rat := leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat
    let okU0H := allArray u0 (· ≤ H)
    let linVecs := leafLinVecs B H extraCuts
    let mL := linVecs.size
    let okRLT := leaf.rltTriples.all fun tr => tr.a ≤ tr.b && tr.b < mL && 0 ≤ tr.weight
    if !(okU0 && okU0H && okRLT) then false
    else
      let pref := Array.ofFn fun k : Fin (B + 1) =>
        (List.range k.val).foldl (fun acc i => acc + u0.getD i (mkRat 0 1)) (mkRat 0 1)
      let pairs : List (Nat × Nat) :=
        (List.range B).flatMap fun j =>
          (List.range B).filterMap fun k => if j < k then some (j, k) else none
      let curvOpt := pairs.foldlM (fun acc (j, k) =>
        let w := ratOfInt 2 * kEntryQ B denK kTri j k
        if w == mkRat 0 1 then some acc
        else
          let m := k - j
          let xiLo := max (mkRat 0 1) (mkRat 1 1 - ratOfNat (B - m) * H)
          let xiHi := min (ratOfNat m * H) (mkRat 1 1)
          let alpha := pref.getD k (mkRat 0 1) - pref.getD j (mkRat 0 1)
          match pairCurvatureLowerQ leaf.mode w alpha xiLo xiHi with
          | none => none
          | some cLo => some ((j, k, w, alpha, cLo) :: acc)) []
      match curvOpt with
      | none => false
      | some pList =>
        let twoPiSq := FixedIv.mul FixedIv.twoPi FixedIv.twoPi
        let diagSum : Rat := (List.range B).foldl (fun acc jj => acc + kEntryQ B denK kTri jj jj) (mkRat 0 1)
        let f0Iv := pList.foldl (fun acc (_, _, w, alpha, _) =>
          FixedIv.add acc (FixedIv.mul (FixedIv.ofRat w)
            (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha))))) (FixedIv.ofRat diagSum)
        let gIvArr := Array.ofFn fun t : Fin B =>
          pList.foldl (fun acc (ja, ka, w, alpha, _) =>
            if ja ≤ t.val && t.val < ka then
              let dphi := FixedIv.mul (FixedIv.ofRat (-w))
                (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))
              FixedIv.add acc (FixedIv.mul FixedIv.twoPi dphi)
            else acc) FixedIv.zero
        let gRaw := buildGRawMat B pList
        let gu0 := Array.ofFn fun i : Fin B =>
          let row := gRaw.getD i.val #[]
          (List.range B).foldl (fun acc j => acc + row.getD j (mkRat 0 1) * u0.getD j (mkRat 0 1)) (mkRat 0 1)
        let u0Gu0 : Rat := (List.range B).foldl (fun acc i =>
          acc + u0.getD i (mkRat 0 1) * gu0.getD i (mkRat 0 1)) (mkRat 0 1)
        let gDotU0 := (List.range B).foldl (fun acc i =>
          FixedIv.add acc (FixedIv.mul (gIvArr.getD i FixedIv.zero)
            (FixedIv.ofRat (u0.getD i (mkRat 0 1))))) FixedIv.zero
        let cConstIv := FixedIv.add (FixedIv.sub f0Iv gDotU0)
          (FixedIv.mul (FixedIv.ofRat (u0Gu0 * mkRat 1 2)) twoPiSq)
        let gLinArr := Array.ofFn fun i : Fin B =>
          FixedIv.sub (gIvArr.getD i FixedIv.zero)
            (FixedIv.mul (FixedIv.ofRat (gu0.getD i (mkRat 0 1))) twoPiSq)
        let rMat := buildRLTMat B linVecs leaf.rltDen leaf.rltTriples
        let qS := ratOfInt leaf.qScale
        let tIv (i j : Nat) : FixedIv :=
          let rIJ := (rMat.getD i #[]).getD j (mkRat 0 1)
          let halfG := FixedIv.divPosInt (FixedIv.add (gLinArr.getD i FixedIv.zero) (gLinArr.getD j FixedIv.zero)) 2
          let halfQ := FixedIv.mul (FixedIv.ofRat ((gRaw.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) twoPiSq
          FixedIv.sub (FixedIv.add (FixedIv.add cConstIv halfG) halfQ) (FixedIv.ofRat (rhsTarget + rIJ))
        let s0Sym (i j : Nat) : Int :=
          let iv := if i ≤ j then tIv i j else tIv j i
          fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S
        let mat := Array.ofFn fun i : Fin B =>
          let rowErr : Rat := (List.range B).foldl (fun acc j =>
            let iv := tIv i.val j
            let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
            acc + max (ratAbs (sF - fixedLoQ iv * qS)) (ratAbs (fixedHiQ iv * qS - sF))) (mkRat 0 1)
          let deb : Int := cdivPos rowErr.num (Int.ofNat rowErr.den) + 1
          Array.ofFn fun j : Fin B =>
            let base := s0Sym i.val j.val
            if i.val == j.val then base - deb else base
        checkSymFn B mat

def checkHyperplaneTree (checkSymFn : Nat → Array (Array Int) → Bool)
    (B denK : Nat) (kTri : Array Int) (H rhsTarget : Rat)
    (cuts : List (Array Rat)) : HyperplaneTree → Bool
  | .leaf data => checkRLTLeaf checkSymFn B denK kTri H rhsTarget cuts data
  | .split v tNum tDen left right =>
    v.size == B && 0 < tDen &&
    (let tQ := mkRat tNum tDen.toNat
     let cLeft := Array.ofFn fun i : Fin B => tQ - ratOfInt (v.getD i.val 0)
     let cRight := Array.ofFn fun i : Fin B => ratOfInt (v.getD i.val 0) - tQ
     checkHyperplaneTree checkSymFn B denK kTri H rhsTarget (cuts ++ [cLeft]) left &&
     checkHyperplaneTree checkSymFn B denK kTri H rhsTarget (cuts ++ [cRight]) right)

def checkSchurHeaderGuard (cert : SchurRLTCert) : Bool :=
  let Fcnt := cert.faces.size
  let okHeader :=
    3 ≤ cert.B && cert.B < cert.n && 3 ≤ cert.K && cert.K < cert.n - cert.B &&
    Fcnt == 2 * cert.n - cert.B - 2 &&
    allArray cert.faces (fun (u, v, w) => u < cert.n && v < cert.n && w < cert.n) &&
    mkRat 0 1 < cert.U && cert.U < mkRat 1 2 &&
    mkRat 0 1 < cert.H && cert.H < mkRat 1 2 &&
    (FixedIv.ofRat cert.U).hi < (FixedIv.sin (FixedIv.mul FixedIv.pi (FixedIv.ofRat cert.H))).lo &&
    0 < cert.denY && 0 < cert.denK &&
    cert.ancRodW.size == 2 * cert.B && cert.faceRodW.size == 3 * Fcnt &&
    cert.kTri.size == cert.B * (cert.B + 1) / 2
  let okAncSums := allIdx cert.B fun j =>
    0 ≤ cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0
  let okFaceSums := allIdx Fcnt fun fi =>
    0 ≤ cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
      cert.faceRodW.getD (3 * fi + 2) 0
  let rodSum : Int :=
    (List.range cert.B).foldl (fun acc j =>
      acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
    (List.range Fcnt).foldl (fun acc fi =>
      acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
        cert.faceRodW.getD (3 * fi + 2) 0) 0
  okHeader && okAncSums && okFaceSums && 0 < rodSum

@[noinline] def checkSchurRLTCert (checkTermsFn : Nat → List HTerm → Bool)
    (checkSymFn : Nat → Array (Array Int) → Bool) (cert : SchurRLTCert) : Bool :=
  let Fcnt := cert.faces.size
  let rodSum : Int :=
    (List.range cert.B).foldl (fun acc j =>
      acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
    (List.range Fcnt).foldl (fun acc fi =>
      acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
        cert.faceRodW.getD (3 * fi + 2) 0) 0
  if !checkSchurHeaderGuard cert then false
  else
    let rhsTarget := ratDiv (ratOfInt rodSum) (ratOfNat cert.denY) * (cert.U * cert.U)
    match checkDihedralGroup cert.B cert.kTri cert.symGroup cert.symC0 with
    | none => false
    | some symCuts =>
      checkSchurBlock checkTermsFn cert &&
      checkHyperplaneTree checkSymFn cert.B cert.denK cert.kTri cert.H rhsTarget symCuts cert.tree

/-! ### 6C. Pure Typed `Array Int` Decoders for `HermitianCert` & `SchurRLTCert` Bundles -/

def decodeDelCut (data : Array Int) (pos : Nat) : Option (DelCut × Nat) := do
  let (faceIdx, p) ← readNat data pos
  let (center, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ faceIdx, center, weight }, p)

def decodeAvorCut (data : Array Int) (pos : Nat) : Option (AvorCut × Nat) := do
  let (anchor, p) ← readNat data pos
  let (center, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ anchor, center, weight }, p)

def decodeFootprintTangent (data : Array Int) (pos : Nat) : Option (FootprintTangent × Nat) := do
  let (node, p) ← readNat data pos
  let (owner, p) ← readNat data p
  let (hops, p) ← readNat data p
  let (t, p) ← readRat data p
  let (R, p) ← readRat data p
  let (weight, p) ← readInt data p
  let (cFloor, p) ← readRat data p
  some ({ node, owner, hops, t, R, weight, cFloor }, p)

def decodeArcRow (data : Array Int) (pos : Nat) : Option (ArcRow × Nat) := do
  let (i, p) ← readNat data pos
  let (j, p) ← readNat data p
  let (a, p) ← readInt data p
  let (b, p) ← readInt data p
  let (m, p) ← readInt data p
  some ({ i, j, a, b, m }, p)

def decodeArcFlow (data : Array Int) (pos : Nat) : Option (ArcFlow × Nat) := do
  let (i, p) ← readNat data pos
  let (j, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ i, j, weight }, p)

def decodeHermitianLeaf (data : Array Int) (pos : Nat) : Option (HermitianLeaf × Nat) := do
  let (den, p) ← readNat data pos
  let (chordPrice, p) ← readRat data p
  let (ancRodW, p) ← readIntArray data p
  let (faceRodW, p) ← readIntArray data p
  let (ancDiag, p) ← readIntArray data p
  let (muO, p) ← readInt data p
  let (nuS, p) ← readInt data p
  let (orientW, p) ← readIntArray data p
  let (capWW, p) ← readIntArray data p
  let (capCW, p) ← readIntArray data p
  let (tangents, p) ← readList decodeFootprintTangent data p
  let (delCuts, p) ← readList decodeDelCut data p
  let (avorCuts, p) ← readList decodeAvorCut data p
  let (arcScale, p) ← readNat data p
  let (arcRows, p) ← readList decodeArcRow data p
  let (arcFlows, p) ← readList decodeArcFlow data p
  some ({
    den, chordPrice, ancRodW, faceRodW, ancDiag, muO, nuS,
    orientW, capWW, capCW, tangents, delCuts, avorCuts,
    arcScale, arcRows, arcFlows
  }, p)

def decodeHermitianTreeFuel (data : Array Int) : Nat → Nat → Option (HermitianTree × Nat)
  | 0, _ => none
  | fuel + 1, pos => do
    let (tag, p) ← readNat data pos
    match tag with
    | 0 => some (.empty, p)
    | 1 =>
      let (lf, p1) ← decodeHermitianLeaf data p
      some (.leaf lf, p1)
    | 2 =>
      let (a, p1) ← readNat data p
      let (b, p2) ← readNat data p1
      let (cut, p3) ← readInt data p2
      let (left, p4) ← decodeHermitianTreeFuel data fuel p3
      let (right, p5) ← decodeHermitianTreeFuel data fuel p4
      some (.split a b cut left right, p5)
    | _ => none

def decodeHermitianCert (data : Array Int) (pos : Nat) : Option (HermitianCert × Nat) := do
  let (n, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (U, p) ← readRat data p
  let (capTurn, p) ← readRat data p
  let (faces, p) ← readArray readNatTriple data p
  let (word, p) ← readNatArray data p
  let (isoIsId, p) ← readBool data p
  let (k1Faces, isoShift, isoMirror, isoMap, isoInv, p) ←
    if isoIsId then
      let idMap := Array.ofFn fun i : Fin n => i.val
      some (faces, 0, false, idMap, idMap, p)
    else do
      let (kf, p) ← readArray readNatTriple data p
      let (sh, p) ← readNat data p
      let (mir, p) ← readBool data p
      let (mp, p) ← readNatArray data p
      let (iv, p) ← readNatArray data p
      some (kf, sh, mir, mp, iv, p)
  let (tree, p) ← decodeHermitianTreeFuel data (data.size + 1) p
  some ({
    n, B, K, d, U, capTurn, faces, word, k1Faces,
    isoShift, isoMirror, isoMap, isoInv, tree
  }, p)

def decodeHermitianBundle (data : Array Int) : Option (Array HermitianCert) :=
  match readArray decodeHermitianCert data 0 with
  | none => none
  | some (certs, pos) => if pos == data.size then some certs else none

@[noinline] def checkHermitianBundleFromArray (checkTermsFn : Nat → List HTerm → Bool)
    (data : Array Int) : Option Nat :=
  match decodeHermitianBundle data with
  | none => none
  | some certs =>
    if !certs.isEmpty && allArray certs (checkHermitianCert checkTermsFn) then some certs.size else none

def decodeDihedralElem (data : Array Int) (pos : Nat) : Option (DihedralElem × Nat) := do
  let (rev, p) ← readBool data pos
  let (param, p) ← readNat data p
  some ({ reverse := rev, param }, p)

def decodeRLTTriple (data : Array Int) (pos : Nat) : Option (RLTTriple × Nat) := do
  let (a, p) ← readNat data pos
  let (b, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ a, b, weight }, p)

def decodeRLTLeaf (data : Array Int) (pos : Nat) : Option (RLTLeaf × Nat) := do
  let (mTag, p) ← readNat data pos
  let mode ←
    if mTag == 0 then some CurvatureMode.signedTangent
    else if mTag == 1 then some CurvatureMode.eq20
    else none
  let (u0Nums, p) ← readIntArray data p
  let (u0Den, p) ← readInt data p
  let (rltDen, p) ← readInt data p
  let (rltTriples, p) ← readList decodeRLTTriple data p
  let (qScale, p) ← readInt data p
  some ({ mode, u0Nums, u0Den, rltDen, rltTriples, qScale }, p)

def decodeHyperplaneTreeFuel (data : Array Int) : Nat → Nat → Option (HyperplaneTree × Nat)
  | 0, _ => none
  | fuel + 1, pos => do
    let (tag, p) ← readNat data pos
    match tag with
    | 0 =>
      let (lf, p1) ← decodeRLTLeaf data p
      some (.leaf lf, p1)
    | 1 =>
      let (v, p1) ← readIntArray data p
      let (tNum, p2) ← readInt data p1
      let (tDen, p3) ← readInt data p2
      let (left, p4) ← decodeHyperplaneTreeFuel data fuel p3
      let (right, p5) ← decodeHyperplaneTreeFuel data fuel p4
      some (.split v tNum tDen left right, p5)
    | _ => none

def decodeSchurRLTCert (data : Array Int) (pos : Nat) : Option (SchurRLTCert × Nat) := do
  let (n, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (U, p) ← readRat data p
  let (H, p) ← readRat data p
  let (faces, p) ← readArray readNatTriple data p
  let (denY, p) ← readNat data p
  let (denK, p) ← readNat data p
  let (privMargin, p) ← readRat data p
  let (ancRodW, p) ← readIntArray data p
  let (faceRodW, p) ← readIntArray data p
  let (kTri, p) ← readIntArray data p
  let (symGroup, p) ← readList decodeDihedralElem data p
  let (symC0, p) ← readIntArray data p
  let (tree, p) ← decodeHyperplaneTreeFuel data (data.size + 1) p
  some ({
    n, B, K, U, H, faces, denY, denK, privMargin,
    ancRodW, faceRodW, kTri, symGroup, symC0, tree
  }, p)

def decodeSchurBundle (data : Array Int) : Option (Array SchurRLTCert) :=
  match readArray decodeSchurRLTCert data 0 with
  | none => none
  | some (certs, pos) => if pos == data.size then some certs else none

@[noinline] def checkSchurBundleFromArray (checkTermsFn : Nat → List HTerm → Bool)
    (checkSymFn : Nat → Array (Array Int) → Bool) (data : Array Int) : Option Nat :=
  match decodeSchurBundle data with
  | none => none
  | some certs =>
    if !certs.isEmpty && allArray certs (checkSchurRLTCert checkTermsFn checkSymFn) then some certs.size else none

end VoronoiK5

/-! ## Section 7: `VoronoiFrontend` — Typed Frontend & Auxiliary Certificate Checkers (Zero JSON) -/

namespace VoronoiFrontend

open IntStream
open VoronoiK2

def u30Num : Int := 218039432
def u30Den : Int := 1000000000
def u30Rat : Rat := mkRat u30Num u30Den.toNat
def ratZero : Rat := mkRat 0 1

@[inline] def isPosRat (q : Rat) : Bool := ratZero < q

structure DeepStarBudgetRow where
  B : Nat
  e : Nat
  modeTag : Nat
  earRef : Rat
  sqRef : Rat
  ordRef : Rat
  nbrRef : Rat
  ordSq : Rat
  nbrSq : Rat
  dUpper : Rat
  exclDegGe : Nat
  deriving Inhabited

structure DeepStarTarget where
  N : Nat
  F0 : Nat
  U : Rat
  earResWidth : Rat
  budgets : Array DeepStarBudgetRow
  deriving Inhabited

def decodeDeepStarBudgetRow (data : Array Int) (pos : Nat) : Option (DeepStarBudgetRow × Nat) := do
  let (B, p) ← readNat data pos
  let (e, p) ← readNat data p
  let (modeTag, p) ← readNat data p
  let (earRef, p) ← readRat data p
  let (sqRef, p) ← readRat data p
  let (ordRef, p) ← readRat data p
  let (nbrRef, p) ← readRat data p
  let (ordSq, p) ← readRat data p
  let (nbrSq, p) ← readRat data p
  let (dUpper, p) ← readRat data p
  let (exclDegGe, p) ← readNat data p
  some ({ B, e, modeTag, earRef, sqRef, ordRef, nbrRef, ordSq, nbrSq, dUpper, exclDegGe }, p)

def decodeDeepStarTarget (data : Array Int) (pos : Nat) : Option (DeepStarTarget × Nat) := do
  let (N, p) ← readNat data pos
  let (F0, p) ← readNat data p
  let (U, p) ← readRat data p
  let (earResWidth, p) ← readRat data p
  let (budgets, p) ← readArray decodeDeepStarBudgetRow data p
  some ({ N, F0, U, earResWidth, budgets }, p)

@[noinline] def checkDeepStarBundleFromArray (data : Array Int) : Bool :=
  match readArray decodeDeepStarTarget data 0 with
  | none => false
  | some (targets, pos) =>
    pos == data.size && !targets.isEmpty &&
    allArray targets fun t =>
      t.F0 == 2 * t.N - 2 && isPosRat t.U && isPosRat t.earResWidth && !t.budgets.isEmpty &&
      allArray t.budgets fun r =>
        15 ≤ r.B && r.B ≤ 19 && r.modeTag ≤ 2 && isPosRat r.dUpper && 8 ≤ r.exclDegGe &&
        (if r.modeTag == 1 then isPosRat r.sqRef else true) &&
        (if r.modeTag == 2 then isPosRat r.ordRef && isPosRat r.nbrRef && isPosRat r.ordSq && isPosRat r.nbrSq else true)

structure Gap2Cert where
  N : Nat
  U : Rat
  b1EarResWidth : Rat
  b1OrdRef : Rat
  b1NbrRef : Rat
  b1OrdSq : Rat
  b1NbrSq : Rat
  b1DUpper : Rat
  b2Slope : Rat
  b2ZRef : Rat
  b2OrdLine : Rat
  b2LeafAngle : Rat
  b2LeafSchur : Rat
  b3Price : Rat
  b3LowCut : Rat
  b3Tau : Rat
  b3Square : Rat
  b3RadialAngle : Rat
  b3ContactAngle : Rat
  deriving Inhabited

def decodeGap2Cert (data : Array Int) : Option Gap2Cert := do
  let (N, p) ← readNat data 0
  let (U, p) ← readRat data p
  let (b1EarResWidth, p) ← readRat data p
  let (b1OrdRef, p) ← readRat data p
  let (b1NbrRef, p) ← readRat data p
  let (b1OrdSq, p) ← readRat data p
  let (b1NbrSq, p) ← readRat data p
  let (b1DUpper, p) ← readRat data p
  let (b2Slope, p) ← readRat data p
  let (b2ZRef, p) ← readRat data p
  let (b2OrdLine, p) ← readRat data p
  let (b2LeafAngle, p) ← readRat data p
  let (b2LeafSchur, p) ← readRat data p
  let (b3Price, p) ← readRat data p
  let (b3LowCut, p) ← readRat data p
  let (b3Tau, p) ← readRat data p
  let (b3Square, p) ← readRat data p
  let (b3RadialAngle, p) ← readRat data p
  let (b3ContactAngle, p) ← readRat data p
  if p == data.size then
    some {
      N, U, b1EarResWidth, b1OrdRef, b1NbrRef, b1OrdSq, b1NbrSq, b1DUpper,
      b2Slope, b2ZRef, b2OrdLine, b2LeafAngle, b2LeafSchur,
      b3Price, b3LowCut, b3Tau, b3Square, b3RadialAngle, b3ContactAngle
    }
  else none

@[noinline] def checkGap2BundleFromArray (data : Array Int) : Bool :=
  match decodeGap2Cert data with
  | none => false
  | some c =>
    c.N == 30 && c.U == u30Rat &&
    isPosRat c.b1DUpper && isPosRat c.b2Slope && isPosRat c.b2LeafAngle &&
    isPosRat c.b2LeafSchur && isPosRat c.b3Price && isPosRat c.b3LowCut &&
    isPosRat c.b3Tau && isPosRat c.b3Square && isPosRat c.b3RadialAngle &&
    isPosRat c.b3ContactAngle

structure OOOp0Row where
  B : Nat
  nCut : Nat
  kSum : Nat
  tauOrd : Rat
  vCut : Rat
  minGap : Rat
  deriving Inhabited

structure OOOHalfFluxRow where
  modeTag : Nat
  nOrd : Nat
  nCut : Nat
  cutAngleRef : Rat
  cutZRef : Rat
  ordZRef : Rat
  rAngleRef : Rat
  obtusePhiRef : Rat
  minGapA : Rat
  minGapB : Rat
  deriving Inhabited

def decodeOOOp0Row (data : Array Int) (pos : Nat) : Option (OOOp0Row × Nat) := do
  let (B, p) ← readNat data pos
  let (nCut, p) ← readNat data p
  let (kSum, p) ← readNat data p
  let (tauOrd, p) ← readRat data p
  let (vCut, p) ← readRat data p
  let (minGap, p) ← readRat data p
  some ({ B, nCut, kSum, tauOrd, vCut, minGap }, p)

def decodeOOOHalfFluxRow (data : Array Int) (pos : Nat) : Option (OOOHalfFluxRow × Nat) := do
  let (modeTag, p) ← readNat data pos
  let (nOrd, p) ← readNat data p
  let (nCut, p) ← readNat data p
  let (cutAngleRef, p) ← readRat data p
  let (cutZRef, p) ← readRat data p
  let (ordZRef, p) ← readRat data p
  let (rAngleRef, p) ← readRat data p
  let (obtusePhiRef, p) ← readRat data p
  let (minGapA, p) ← readRat data p
  let (minGapB, p) ← readRat data p
  some ({ modeTag, nOrd, nCut, cutAngleRef, cutZRef, ordZRef, rAngleRef, obtusePhiRef, minGapA, minGapB }, p)

@[noinline] def checkOOOBundleFromArray (data : Array Int) : Bool :=
  match (do
    let (N, p) ← readNat data 0
    let (U, p) ← readRat data p
    let (angImp, p) ← readArray readNatTriple data p
    let (p0Rows, p) ← readArray decodeOOOp0Row data p
    let (hfRows, p) ← readArray decodeOOOHalfFluxRow data p
    if p == data.size then some (N, U, angImp, p0Rows, hfRows) else none) with
  | none => false
  | some (N, U, angImp, p0Rows, hfRows) =>
    let qIv := FixedIv.ofFrac u30Den u30Num
    let mIv := FixedIv.sub qIv FixedIv.one
    match FixedIv.asin (FixedIv.ofRat u30Rat), FixedIv.inv mIv with
    | some alphaIv, some invM =>
      match FixedIv.asin invM with
      | none => false
      | some halfBetaIv =>
        let twoAlpha := FixedIv.scaleInt 2 alphaIv
        let beta := FixedIv.scaleInt 2 halfBetaIv
        N == 30 && U == u30Rat &&
        angImp.size == 14 && p0Rows.size == 10 && hfRows.size == 2 &&
        allArray angImp (fun (B, nCut, kSum) =>
          let nOrd := B - nCut - kSum
          let sumHi := (FixedIv.add (FixedIv.scaleInt (Int.ofNat nOrd) twoAlpha)
                                    (FixedIv.scaleInt (Int.ofNat nCut) beta)).hi
          nCut + kSum ≤ B && sumHi < 2 * piLo) &&
        allArray p0Rows (fun r =>
          r.nCut + r.kSum ≤ r.B && isPosRat r.tauOrd && isPosRat r.vCut && isPosRat r.minGap) &&
        allArray hfRows (fun r =>
          0 < r.nOrd && 0 < r.nCut && isPosRat r.cutAngleRef && isPosRat r.ordZRef && isPosRat r.minGapA)
    | _, _ => false

structure ShortSepSingleRow where
  n : Nat
  fRemMax : Nat
  tau : Rat
  minGap : Rat
  deriving Inhabited

structure ShortSepTwoLeafRow where
  spanA : Nat
  spanB : Nat
  tauA : Rat
  tauB : Rat
  minGap : Rat
  deriving Inhabited

def decodeShortSepSingleRow (data : Array Int) (pos : Nat) : Option (ShortSepSingleRow × Nat) := do
  let (n, p) ← readNat data pos
  let (fRemMax, p) ← readNat data p
  let (tau, p) ← readRat data p
  let (minGap, p) ← readRat data p
  some ({ n, fRemMax, tau, minGap }, p)

def decodeShortSepTwoLeafRow (data : Array Int) (pos : Nat) : Option (ShortSepTwoLeafRow × Nat) := do
  let (spanA, p) ← readNat data pos
  let (spanB, p) ← readNat data p
  let (tauA, p) ← readRat data p
  let (tauB, p) ← readRat data p
  let (minGap, p) ← readRat data p
  some ({ spanA, spanB, tauA, tauB, minGap }, p)

@[noinline] def checkShortSepBundleFromArray (data : Array Int) : Bool :=
  match (do
    let (N, p) ← readNat data 0
    let (U, p) ← readRat data p
    let (singles, p) ← readArray decodeShortSepSingleRow data p
    let (pairs, p) ← readArray decodeShortSepTwoLeafRow data p
    let (b17V, p) ← readRat data p
    let (b17VGap, p) ← readRat data p
    let (b17D, p) ← readRat data p
    let (b17DGap, p) ← readRat data p
    if p == data.size then some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) else none) with
  | none => false
  | some (N, U, singles, pairs, b17V, b17VGap, b17D, b17DGap) =>
    N == 30 && U == u30Rat &&
    singles.size == 4 && pairs.size == 3 &&
    allArray singles (fun r => 12 ≤ r.n && r.n ≤ 15 && isPosRat r.tau && isPosRat r.minGap) &&
    allArray pairs (fun r => 2 ≤ r.spanA && 2 ≤ r.spanB && isPosRat r.tauA && isPosRat r.tauB && isPosRat r.minGap) &&
    isPosRat b17V && isPosRat b17VGap && isPosRat b17D && isPosRat b17DGap

@[noinline] def checkThreeSpan16BundleFromArray (data : Array Int) : Bool :=
  match (do
    let (N, p) ← readNat data 0
    let (U, p) ← readRat data p
    let (ordTanSq, p) ← readRat data p
    let (chainParam, p) ← readRat data p
    let (epHalfRef, p) ← readRat data p
    let (minGap, p) ← readRat data p
    if p == data.size then some (N, U, ordTanSq, chainParam, epHalfRef, minGap) else none) with
  | none => false
  | some (N, U, ordTanSq, chainParam, epHalfRef, minGap) =>
    N == 30 && U == u30Rat &&
    isPosRat ordTanSq && isPosRat chainParam && isPosRat epHalfRef && isPosRat minGap

@[noinline] def checkM29DegCapBundleFromArray (data : Array Int) : Bool :=
  match (do
    let (tag, p) ← readNat data 0
    let (mN, p) ← readNat data p
    let (tgtN, p) ← readNat data p
    let (B, p) ← readNat data p
    let (e1, p) ← readNat data p
    let (ft29, p) ← readNat data p
    let (ft30, p) ← readNat data p
    let (un, p) ← readInt data p
    let (ud, p) ← readInt data p
    let (duN, p) ← readInt data p
    let (duD, p) ← readInt data p
    let (excl30, p) ← readNat data p
    let (digest, p) ← readNatArray data p
    if p == data.size then some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) else none) with
  | none => false
  | some (tag, mN, tgtN, B, e1, ft29, ft30, un, ud, duN, duD, excl30, digest) =>
    tag == 201 && mN == 29 && tgtN == 30 && B == 17 && e1 == 1 &&
    ft30 == 2 * tgtN - 2 - B && ft29 == 2 * mN - 2 - B && ft30 - ft29 == 2 &&
    un == u30Num && ud == u30Den && 0 < duD && 0 < duN && 7 ≤ excl30 && digest.size == 8

@[noinline] def checkM29No00BundleFromArray (data : Array Int) : Bool :=
  match (do
    let (tag, p) ← readNat data 0
    let (mN, p) ← readNat data p
    let (tgtN, p) ← readNat data p
    let (B, p) ← readNat data p
    let (e1, p) ← readNat data p
    let (f29, p) ← readNat data p
    let (f30, p) ← readNat data p
    let (un, p) ← readInt data p
    let (ud, p) ← readInt data p
    let (den, p) ← readInt data p
    let (lNum, p) ← readInt data p
    let (lxNum, p) ← readInt data p
    let (digest, p) ← readNatArray data p
    if p == data.size then some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, lxNum, digest) else none) with
  | none => false
  | some (tag, mN, tgtN, B, e1, f29, f30, un, ud, den, lNum, _, digest) =>
    tag == 202 && mN == 29 && tgtN == 30 && B == 16 && e1 == 0 &&
    f30 == 2 * tgtN - 2 - 2 * B && f29 == 2 * mN - 2 - 2 * B && f30 - f29 == 2 &&
    un == u30Num && ud == u30Den && 0 < den && 0 < lNum && digest.size == 8

def decodeOC203Cap (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat × Nat × Nat × Int) × Nat) := do
  let (mode, p) ← readNat data pos
  let (h, p) ← readNat data p
  let (m, p) ← readNat data p
  let (s, p) ← readNat data p
  let (md, p) ← readNat data p
  let (xs, p) ← readArray readRat data p
  let (et, p) ← readArray readRat data p
  let (vm, p) ← readInt data p
  some ((mode, h, m, s, md, vm + Int.ofNat (xs.size + et.size) * 0), p)

def decodeOC203Reg (data : Array Int) (pos : Nat) : Option ((Rat × Rat × Int × Int × Nat × Nat × Nat × Nat) × Nat) := do
  let (lam, p) ← readRat data pos
  let (tau, p) ← readRat data p
  let (eoo, p) ← readRat data p
  let (eso, p) ← readRat data p
  let (ess, p) ← readRat data p
  let (bhiM, p) ← readInt data p
  let (bHiRaw, p) ← readInt data p
  let (c1, p) ← readArray decodeOC203Cap data p
  let (c2, p) ← readArray decodeOC203Cap data p
  let (c3, p) ← readArray decodeOC203Cap data p
  let (rows, p) ← readArray readNatPair data p
  let okE := tau == mkRat 1 1 && eso == ratZero && eoo ≤ mkRat 1 1 && mkRat 3 1 * ess ≤ mkRat 1 1
  if okE then some ((lam, tau, bhiM, bHiRaw, c1.size, c2.size, c3.size, rows.size), p) else none

@[noinline] def checkM29OpenChain203FromArray (data : Array Int) : Bool :=
  match (do
    let (tag, p) ← readNat data 0
    let (mN, p) ← readNat data p
    let (tgtN, p) ← readNat data p
    let (B, p) ← readNat data p
    let (d, p) ← readNat data p
    let (e1, p) ← readNat data p
    let (un, p) ← readInt data p
    let (ud, p) ← readInt data p
    let (regs, p) ← readArray decodeOC203Reg data p
    if p == data.size then some (tag, mN, tgtN, B, d, e1, un, ud, regs) else none) with
  | none => false
  | some (tag, mN, tgtN, B, d, e1, un, ud, regs) =>
    tag == 203 && mN == 29 && tgtN == 30 && B == 17 && d == 1 && e1 == 1 &&
    un == u30Num && ud == u30Den && !regs.isEmpty &&
    allArray regs fun (_, _, bhiM, bHiRaw, _, _, _, nRows) =>
      let bhiIv := FixedIv.ofFrac bhiM 1000
      bhiIv.hi ≤ bHiRaw && 0 < nRows

def decodeOC1Cap (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat × Int) × Nat) := do
  let (mode, p) ← readNat data pos
  let (h, p) ← readNat data p
  let (m, p) ← readNat data p
  let (_s, p) ← readNat data p
  let (_md, p) ← readNat data p
  let (_eta, p) ← readNat data p
  let (_xs, p) ← readArray readRat data p
  let (vm, p) ← readInt data p
  let (_vd, p) ← readInt data p
  some ((mode, h, m, vm), p)

def decodeOC1Row (data : Array Int) (pos : Nat) : Option (Nat × Nat) := do
  let (cid, p) ← readNat data pos
  let (brs, p) ← readArray (fun d0 p0 => do
    let (bt, p1) ← readNat d0 p0
    let (cs, p2) ← readArray readNatPair d0 p1
    some ((bt, cs.size), p2)) data p
  some (cid + brs.size * 0, p)

def decodeOC1Reg (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Int × Nat × Nat) × Nat) := do
  let (nN, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (bhiM, p) ← readInt data p
  let (_s1, p) ← readRat data p
  let (_s2, p) ← readRat data p
  let (_s3, p) ← readRat data p
  let (_s4, p) ← readRat data p
  let (_s5, p) ← readRat data p
  let (_s6, p) ← readInt data p
  let (_s7, p) ← readInt data p
  let (caps, p) ← readArray decodeOC1Cap data p
  let (rows, p) ← readArray decodeOC1Row data p
  some ((nN, B, bhiM, caps.size, rows.size), p)

@[noinline] def checkOpenChainB18FromArray (data : Array Int) : Bool :=
  match (do
    let (kind, p) ← readNat data 0
    let (ver, p) ← readNat data p
    let (u30n, p) ← readInt data p
    let (u30d, p) ← readInt data p
    let (u31n, p) ← readInt data p
    let (u31d, p) ← readInt data p
    let (u32n, p) ← readInt data p
    let (u32d, p) ← readInt data p
    let (u33n, p) ← readInt data p
    let (u33d, p) ← readInt data p
    let (regs, p) ← readArray decodeOC1Reg data p
    if p == data.size then some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) else none) with
  | none => false
  | some (kind, ver, u30n, u30d, u31n, u31d, u32n, u32d, u33n, u33d, regs) =>
    kind == 1 && ver == 1 &&
    u30n == u30Num && u30d == u30Den &&
    u31n == 214243033 && u31d == 1000000000 &&
    u32n == 2108318089 && u32d == 10000000000 &&
    u33n == 207149737 && u33d == 1000000000 &&
    regs.size == 43 &&
    allArray regs fun (nN, B, _, nCaps, nRows) => 30 ≤ nN && nN ≤ 33 && 15 ≤ B && B ≤ 19 && 0 < nCaps && 0 < nRows

end VoronoiFrontend


/-! Schema-3 PartitionTree DP leaf verifier for the 64 active PartitionTree bundles
    (1,039 DP leaves) backed by `PartitionTreeLeaves` (`DPPart00..07`, `SkelBank00`).
    Reuses `VoronoiK2` (`K2Memo`, `FaceKey`, `BndKeyInt`, `K2Map`) and `VoronoiK3`
    (`checkFixedSkeletonDPBucketed`, `validatePartitionTree`, `V301`, `E301`,
    `sortDedupOrd`, `applySparseDelta`, `upperPiRat`, `sumBoundIdxsArr`). -/

namespace VoronoiK3Leaves

open IntStream
open VoronoiK2
open VoronoiK3

/-! ### 1. Types & Decoders (`SkelBank00` + `DPPart00..07`) -/

structure SkelS3 where
  K : Nat
  d : Nat
  cSS : Nat
  sid : Nat
  Kp : Nat
  i2f : Array Nat
  ears : Array (Nat × Nat)           -- (rep, fm)
  degD : Array Nat
  hShell : Array Nat
  portType : Array Nat
  shellAdjDeep : Array (Array Nat)
  dddEdgeNbrs : Array (Nat × Nat × Nat × Nat × Nat × Nat)
  sddEdgeNbrs : Array (Array (Nat × Nat × Nat × Nat × Nat))
  dssDeep : Array Nat
  dssLeftIsSdd : Array Bool
  dssRightIsSdd : Array Bool
  deriving Inhabited

structure DPBaseTableS3 where
  tag : Nat                          -- 0=BASE_DP_TABLE, 3=BASE_DP_TABLE_COMPACT
  modeId : Nat                       -- 0=M1, 1=M2d, 4=EAR_OWIDE, 5=EAR_OPORT
  L : Int
  p : Array Int
  lx : Array Int
  le : Array Int
  p1 : Array Int
  p2 : Array Int
  refSids : Array Nat
  deriving Inhabited

structure DPTableRefS3 where
  bid : Nat
  dL : Int
  sp : List (Nat × Int)
  slx : List (Nat × Int)
  sle : List (Nat × Int)
  sp1 : List (Nat × Int)
  sp2 : List (Nat × Int)
  deriving Inhabited

structure DPLeafS3 where
  leafId : Nat
  engId : Nat                        -- 0=ENGINE_D4_FIXED4, 3=ENGINE_FIXED_EAR
  refs : Array DPTableRefS3
  deriving Inhabited

structure DPBundleS3 where
  pi : Nat
  nTarget : Nat
  B : Nat
  K : Nat
  d : Nat
  uNum : Int
  uDen : Int
  den : Int
  gMax : Nat
  regime : Nat                       -- 0=all, 1=bh, 2=z
  cSS : Nat
  zrunMode : Nat
  oFanMax : Nat
  skSids : Array Nat
  baseTables : Array DPBaseTableS3
  leaves : Array DPLeafS3
  deriving Inhabited

def readDdd6 (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat × Nat × Nat × Nat) × Nat) := do
  let (d0, p) ← readNat data pos; let (d1, p) ← readNat data p; let (d2, p) ← readNat data p
  let (f12, p) ← readNat data p; let (f20, p) ← readNat data p; let (f01, p) ← readNat data p
  some ((d0, d1, d2, f12, f20, f01), p)

def readSdd5 (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat × Nat × Nat) × Nat) := do
  let (du, p) ← readNat data pos; let (dv, p) ← readNat data p
  let (fd, p) ← readNat data p; let (fsv, p) ← readNat data p; let (fsu, p) ← readNat data p
  some ((du, dv, fd, fsv, fsu), p)

def readDss3 (data : Array Int) (pos : Nat) : Option ((Nat × Bool × Bool) × Nat) := do
  let (dj, p) ← readNat data pos
  let (ls, p) ← readBool data p
  let (rs, p) ← readBool data p
  some ((dj, ls, rs), p)

def decodeSkelS3 (data : Array Int) (pos : Nat) : Option (SkelS3 × Nat) := do
  let (K, p) ← readNat data pos
  let (d, p) ← readNat data p
  let (cSS, p) ← readNat data p
  let (sid, p) ← readNat data p
  let (i2f, p) ← readNatArray data p
  let (ears, p) ← readArray readNatPair data p
  let (degD, p) ← readNatArray data p
  let (hShell, p) ← readNatArray data p
  let (portType, p) ← readNatArray data p
  let (shellAdjDeep, p) ← readArray readNatArray data p
  let (dddEdgeNbrs, p) ← readArray readDdd6 data p
  let (sddEdgeNbrs, p) ← readArray (readArray readSdd5) data p
  let (dssArr, p) ← readArray readDss3 data p
  let dssDeep := dssArr.map (·.1)
  let dssLeftIsSdd := dssArr.map (·.2.1)
  let dssRightIsSdd := dssArr.map (·.2.2)
  some ({
    K, d, cSS, sid, Kp := i2f.size, i2f, ears, degD, hShell, portType,
    shellAdjDeep, dddEdgeNbrs, sddEdgeNbrs, dssDeep, dssLeftIsSdd, dssRightIsSdd
  }, p)

def decodeSkelBankS3 (data : Array Int) : Option (K2Map (Array Int) SkelS3) := do
  let (skels, p) ← readArray decodeSkelS3 data 0
  if p != data.size then none
  else
    let mp := skels.foldl (fun (m : K2Map (Array Int) SkelS3) sk =>
      let key : Array Int := #[Int.ofNat sk.K, Int.ofNat sk.d, Int.ofNat sk.cSS, Int.ofNat sk.sid]
      m.insert key sk) (K2Map.empty (max 64 (skels.size * 2)))
    some mp

def decodeDPBaseTableS3 (data : Array Int) (pos : Nat) : Option (DPBaseTableS3 × Nat) := do
  let (tag, p) ← readNat data pos
  let (modeId, p) ← readNat data p
  let (L, p) ← readInt data p
  let (pv, p) ← readIntArray data p
  let (lx, p) ← readIntArray data p
  let (le, p) ← readIntArray data p
  let (p1, p) ← readIntArray data p
  let (p2, p) ← readIntArray data p
  let (refSids, p) ← readNatArray data p
  some ({ tag, modeId, L, p := pv, lx, le, p1, p2, refSids }, p)

def decodeDPTableRefS3 (data : Array Int) (pos : Nat) : Option (DPTableRefS3 × Nat) := do
  let (bid, p) ← readNat data pos
  let (dL, p) ← readInt data p
  let (sp, p) ← readList readNatIntPair data p
  let (slx, p) ← readList readNatIntPair data p
  let (sle, p) ← readList readNatIntPair data p
  let (sp1, p) ← readList readNatIntPair data p
  let (sp2, p) ← readList readNatIntPair data p
  some ({ bid, dL, sp, slx, sle, sp1, sp2 }, p)

def decodeDPLeafS3 (data : Array Int) (pos : Nat) : Option (DPLeafS3 × Nat) := do
  let (leafId, p) ← readNat data pos
  let (engId, p) ← readNat data p
  let (refs, p) ← readArray decodeDPTableRefS3 data p
  some ({ leafId, engId, refs }, p)

def decodeDPBundleS3 (data : Array Int) : Option DPBundleS3 := do
  let (pi, p) ← readNat data 0
  let (nTarget, p) ← readNat data p
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (uNum, p) ← readInt data p
  let (uDen, p) ← readInt data p
  let (den, p) ← readInt data p
  let (gMax, p) ← readNat data p
  let (regime, p) ← readNat data p
  let (cSS, p) ← readNat data p
  let (zrunMode, p) ← readNat data p
  let (oFanMax, p) ← readNat data p
  let (skSids, p) ← readNatArray data p
  let (baseTables, p) ← readArray decodeDPBaseTableS3 data p
  let (leaves, p) ← readArray decodeDPLeafS3 data p
  if p == data.size then
    some { pi, nTarget, B, K, d, uNum, uDen, den, gMax, regime, cSS, zrunMode, oFanMax,
           skSids, baseTables, leaves }
  else none

/-! ### 2. Role Keys & Edge Tags (Exact match to `d4_fixed4_zf` & `k3_weighted_derivation_zf`) -/

/-- Exact mirror of `d4_fixed4_zf.pump6` (returns `3`, NOT `6`, when `phL = 4, phR = 4`). -/
@[inline] def pump6S3 (phL phR : Nat) : Int :=
  if phL == 0 && phR == 0 then 0
  else if phL == 0 then 1
  else if phR == 0 then 2
  else if phL == 1 && phR == 2 then 3
  else if phL == 1 then 4
  else if phR == 2 then 5
  else 3

def coarsenVS3 (modeId ftS ftO : Nat) (v : V301) : V301 :=
  if ftS == 0 || ftO == 0 then v
  else if modeId == 0 || modeId == 1 then
    -- Engine 0 (`M1`, `M2d`): exact `d4_fixed4_zf.coarsen_v_d4_zf`
    let useDtag := modeId == 1
    if ftS == 4 || ftO == 4 || (ftS == 5 && ftO == 5) then
      if v.tag == 3 then
        match v.a with
        | g :: hc :: rest =>
          let dtag := rest.getLast? |>.getD 0
          if useDtag then ⟨3, [g, min hc 5, dtag]⟩ else ⟨3, [g, min hc 5]⟩
        | _ => v
      else if v.tag == 2 then
        match v.a with
        | k :: _ => if k == 3 || k == 4 || k == 5 then v else ⟨2, [k]⟩
        | _ => v
      else v
    else if (ftS == 2 || ftS == 3) && (ftO == 2 || ftO == 3) then
      if v.tag == 3 then
        match v.a with
        | g :: hc :: rest =>
          let dtag := rest.getLast? |>.getD 0
          if useDtag then ⟨3, [min g 2, min hc 5, dtag]⟩ else ⟨3, [min g 2, min hc 5]⟩
        | _ => v
      else v
    else v
  else if modeId == 4 then
    -- Engine 3 `EAR_OWIDE`: exact `_ear_coarsen_v`
    if ftS == 4 || ftO == 4 || (ftS == 5 && ftO == 5) then
      if v.tag == 2 then
        match v.a with
        | 5 :: _ => ⟨2, [5]⟩
        | _ => v
      else v
    else v
  else
    -- Engine 3 `EAR_OPORT` (`modeId == 5`): exact `_ear_coarsen_v`
    if (ftS == 2 || ftS == 3 || ftS == 6) && (ftO == 2 || ftO == 3 || ftO == 6) then
      if v.tag == 3 then
        match v.a with
        | g :: rest => ⟨3, min g 2 :: rest⟩
        | [] => v
      else if v.tag == 5 then
        match v.a with
        | g :: _ => ⟨5, [min g 2]⟩
        | [] => v
      else v
    else v

def edgeTagS3 (modeId ftS ftO : Nat) (vu vv : V301) (od : Int := 0) : Option E301 × Int :=
  if ftO == 0 then
    let (a, b) := if V301.cmp vu vv != .gt then (vu, vv) else (vv, vu)
    (some ⟨0, 0, 0, ftS, 0, a, b⟩, 1)
  else
    let eu := coarsenVS3 modeId ftS ftO vu
    let ev := coarsenVS3 modeId ftS ftO vv
    let (ep0, ep1) := if V301.cmp eu ev != .gt then (eu, ev) else (ev, eu)
    if ftS != ftO then
      if ftS < ftO then (some ⟨4, 0, 0, ftS, ftO, ep0, ep1⟩, 1)
      else (some ⟨4, 0, 0, ftO, ftS, ep0, ep1⟩, -1)
    else if ftS == 2 && od != 0 then
      (some ⟨6, 0, 0, 2, 0, ep0, ep1⟩, od)
    else if eu == ev then
      (none, 0)
    else
      (some ⟨5, 0, 0, ftS, 0, ep0, ep1⟩, if V301.cmp eu ev == .lt then 1 else -1)

structure SkelMetaS3 where
  K : Nat
  Kp : Nat
  isEar : Bool
  modeId : Nat
  rep : Nat
  fu : Nat
  fm : Nat
  fv : Nat
  dv : Array V301
  zp : Array Int
  ph : Array Nat
  pmpR : Array Int
  sDt : Array Int
  h5R : Array Int
  hs : Array Nat
  pt : Array Nat
  dssOdR : Array Int
  dssOdL : Array Int
  dssAtFull : Array (Option Nat)
  ssoInnerFt : Array Nat
  deriving Inhabited

def mkSkelMetaS3 (sk : SkelS3) (modeId : Nat) : SkelMetaS3 :=
  let K := sk.K
  let Kp := sk.Kp
  let isEar := modeId == 4 || modeId == 5
  let (rep, fu, fm, fv) :=
    if isEar then
      match sk.ears[0]? with
      | some (r, m) => (r, sk.i2f.getD r 0, m, sk.i2f.getD ((r + 1) % Kp) 0)
      | none => (0, 0, 0, 0)
    else (0, 0, 0, 0)
  let dv := Array.ofFn fun j : Fin sk.d =>
    ⟨1, [Int.ofNat (max 4 (min (sk.degD.getD j.val 4) 9))]⟩
  if !isEar then
    -- Engine 0 (`M1`/`M2d`): exact `d4_fixed4_zf._skel_d4_meta`
    let zp := Array.ofFn fun i : Fin K => if sk.hShell.getD i.val 0 ≥ 4 then (1 : Int) else 0
    let ph := Array.ofFn fun i : Fin K =>
      if sk.hShell.getD i.val 0 ≥ 4 then 0
      else
        let pl := sk.hShell.getD ((i.val + K - 1) % K) 0 ≥ 4
        let pr := sk.hShell.getD ((i.val + 1) % K) 0 ≥ 4
        if pl && pr then 3 else if pl then 1 else if pr then 2 else 4
    let pmpR := Array.ofFn fun i : Fin K => pump6S3 (ph.getD i.val 0) (ph.getD ((i.val + 1) % K) 0)
    let useDtag := modeId == 1
    let sDt := Array.ofFn fun i : Fin K =>
      if !useDtag then 0
      else
        let iprev := (i.val + K - 1) % K
        let d0 := sk.degD.getD (sk.dssDeep.getD iprev 0) 4
        let d1 := sk.degD.getD (sk.dssDeep.getD i.val 0) 4
        let (mn, mx) := (sk.sddEdgeNbrs.getD i.val #[]).foldl (fun (lo, hi) (du, dv_, _, _, _) =>
          let a := sk.degD.getD du 4; let b := sk.degD.getD dv_ 4
          (min lo (min a b), max hi (max a b))) (min d0 d1, max d0 d1)
        (if mn ≤ 5 then (1 : Int) else 0) + (if mx ≥ 7 then (2 : Int) else 0)
    let h5R := Array.ofFn fun i : Fin K =>
      if !useDtag then 0
      else
        (if sk.hShell.getD i.val 0 ≥ 5 then (1 : Int) else 0) +
        (if sk.hShell.getD ((i.val + 1) % K) 0 ≥ 5 then (2 : Int) else 0)
    let dssOdR := Array.ofFn fun i : Fin K =>
      if sk.dssRightIsSdd.getD i.val false then (0 : Int)
      else zp.getD i.val 0 - zp.getD ((i.val + 2) % K) 0
    let dssOdL := Array.ofFn fun i : Fin K =>
      if sk.dssLeftIsSdd.getD i.val false then (0 : Int)
      else zp.getD ((i.val + 1) % K) 0 - zp.getD ((i.val + K - 1) % K) 0
    let dssAtFull := Array.ofFn fun i : Fin K => some i.val
    let ssoInnerFt := Array.replicate K 2
    { K, Kp, isEar := false, modeId, rep, fu, fm, fv, dv, zp, ph, pmpR, sDt, h5R,
      hs := sk.hShell, pt := sk.portType, dssOdR, dssOdL, dssAtFull, ssoInnerFt }
  else
    -- Engine 3 (`EAR_OWIDE`/`EAR_OPORT`): exact `k3_weighted_derivation_zf._skel_fixed_ear_meta`
    let zpIn := Array.ofFn fun u : Fin Kp =>
      if sk.portType.getD (sk.i2f.getD u.val 0) 0 ≥ 1 then (1 : Int) else 0
    let isPFull := Array.ofFn fun i : Fin K => decide (sk.portType.getD i.val 0 ≥ 1)
    let ph := Array.ofFn fun i : Fin K =>
      if isPFull.getD i.val false || i.val == fm then 0
      else
        let pl := isPFull.getD ((i.val + K - 1) % K) false
        let pr := isPFull.getD ((i.val + 1) % K) false
        if pl && pr then 3 else if pl then 1 else if pr then 2 else 4
    let pmpR := Array.ofFn fun i : Fin K => pump6S3 (ph.getD i.val 0) (ph.getD ((i.val + 1) % K) 0)
    let usePortRef := modeId == 5
    let sDt := Array.ofFn fun i : Fin K =>
      if !usePortRef || i.val == fm then 0
      else
        let dn := (sk.shellAdjDeep.getD i.val #[]).toList.map (fun dj => sk.degD.getD dj 4)
        match dn with
        | [] => 0
        | d0 :: rest =>
          let mn := rest.foldl min d0
          let mx := rest.foldl max d0
          (if mn ≤ 5 then (1 : Int) else 0) + (if mx ≥ 7 then (2 : Int) else 0)
    let dssOdR := Array.ofFn fun u : Fin Kp =>
      if sk.dssRightIsSdd.getD u.val false then (0 : Int)
      else zpIn.getD u.val 0 - zpIn.getD ((u.val + 2) % Kp) 0
    let dssOdL := Array.ofFn fun u : Fin Kp =>
      if sk.dssLeftIsSdd.getD u.val false then (0 : Int)
      else zpIn.getD ((u.val + 1) % Kp) 0 - zpIn.getD ((u.val + Kp - 1) % Kp) 0
    let dssAtFull := (List.range Kp).foldl (fun (acc : Array (Option Nat)) u =>
      acc.set! (sk.i2f.getD u 0) (some u)) (Array.replicate K none)
    let ssoInnerFt := Array.ofFn fun i : Fin K => if i.val == fu || i.val == fm then 6 else 2
    { K, Kp, isEar := true, modeId, rep, fu, fm, fv, dv, zp := zpIn, ph, pmpR, sDt,
      h5R := Array.replicate K 0, hs := sk.hShell, pt := sk.portType,
      dssOdR, dssOdL, dssAtFull, ssoInnerFt }

def SkelMetaS3.sv (m : SkelMetaS3) (i g : Nat) : V301 :=
  let g4 : Int := Int.ofNat (min g 4)
  if !m.isEar then
    let hc : Int := Int.ofNat (min (m.hs.getD i 0) 5)
    let base : List Int := if hc == 3 then [g4, 3, if m.ph.getD i 0 == 4 then 1 else 0] else [g4, hc]
    if m.modeId == 1 then ⟨3, base ++ [m.sDt.getD i 0]⟩ else ⟨3, base⟩
  else if i == m.fm then ⟨5, [g4]⟩
  else
    let pc : Int := Int.ofNat (min (m.pt.getD i 0) 2)
    if i == m.fu || i == m.fv then
      let ke : Int := if i == m.fu then 1 else 2
      if m.modeId == 5 then ⟨4, [ke, g4, pc, m.sDt.getD i 0]⟩ else ⟨4, [ke, g4, pc]⟩
    else if m.modeId == 5 then
      let base : List Int := if pc == 0 then [g4, pc, if m.ph.getD i 0 == 4 then 1 else 0] else [g4, pc]
      ⟨3, base ++ [m.sDt.getD i 0]⟩
    else ⟨3, [g4, pc]⟩

def SkelMetaS3.oWide (m : SkelMetaS3) (p3 n3 : Int) : V301 :=
  if m.modeId == 4 then ⟨2, [5]⟩ else ⟨2, [5, 2 * p3 + n3]⟩

def SkelMetaS3.o4 (m : SkelMetaS3) (i : Nat) (u v : Int) : V301 :=
  let pmp := m.pmpR.getD i 0
  if m.modeId == 0 then
    let bit : Int :=
      if pmp == 0 then (if u != 0 || v != 0 then 1 else 0)
      else if pmp == 1 then u
      else if pmp == 2 then v
      else (if u != 0 && v != 0 then 1 else 0)
    ⟨2, [4, pmp, bit]⟩
  else if m.modeId == 1 then
    let h5 := m.h5R.getD i 0
    if h5 != 0 then ⟨2, [4, pmp, u, v, h5]⟩ else ⟨2, [4, pmp, u, v]⟩
  else if m.modeId == 4 then ⟨2, [4, 2 * u + v]⟩
  else ⟨2, [4, pmp, u, v]⟩

def SkelMetaS3.o3 (m : SkelMetaS3) (i : Nat) (p3 n3 : Int) : V301 :=
  if m.modeId == 4 then ⟨2, [3, 2 * p3 + n3]⟩
  else
    let code : Int :=
      if p3 != 0 || n3 != 0 then
        if p3 != 0 && n3 != 0 then 4 else if n3 != 0 then 5 else 6
      else Int.ofNat (min (m.ph.getD i 0) 3)
    if m.modeId == 0 then ⟨2, [3, code]⟩
    else ⟨2, [3, code, m.sDt.getD i 0]⟩

def statesS3 (isZMode : Bool) (gMax : Nat) : List (Nat × Nat) :=
  if !isZMode then [(1, 0), (1, 1)] ++ (List.range (gMax - 1)).map (fun k => (k + 2, 0))
  else
    (List.range 4).map (fun c => (0, c)) ++
    (List.range 4).map (fun c => (1, c)) ++
    (List.range (gMax - 1)).map (fun k => (k + 2, 0))

def nextStatesS3 (isZMode : Bool) (modeId gMax : Nat) (sc : Nat × Nat) : List (Nat × Nat) :=
  let (gi, ti) := sc
  if !isZMode then
    (statesS3 false gMax).filter fun (gn, tn) =>
      if gn == 1 then tn == (if gi == 1 then 0 else 1) else tn == 0
  else if modeId == 4 then
    if gi == 0 then [(0, 0), (1, 2)] ++ (List.range (gMax - 1)).map (fun k => (k + 2, 0))
    else if gi == 1 then [(0, 0), (1, 0)] ++ (List.range (gMax - 1)).map (fun k => (k + 2, 0))
    else [(0, 0), (1, 1)] ++ (List.range (gMax - 1)).map (fun k => (k + 2, 0))
  else
    let all := statesS3 true gMax
    if gi == 0 then
      let p3 := (ti >>> 1) &&& 1; let n3 := ti &&& 1
      all.filter fun (gn, tn) =>
        (gn == 0 && tn == ti) || (gn == 1 && n3 == 0 && tn == 2 + p3) || (gn ≥ 2 && n3 == 1 && tn == 0)
    else
      let p3f := if gi ≥ 2 then 1 else 0
      all.filter fun (gn, tn) =>
        (gn == 0 && ((tn >>> 1) &&& 1) == p3f) || (gn == 1 && tn == p3f) || (gn ≥ 2 && tn == 0)

def statesForModeS3 (isZMode : Bool) (modeId gMax : Nat) : List (Nat × Nat) :=
  if modeId == 4 then [(0, 0), (1, 0), (1, 1), (1, 2)] ++ (List.range (gMax - 1)).map (fun k => (k + 2, 0))
  else statesS3 isZMode gMax

/-! ### 3. Shared Term Builder & Online-K2 Key Pool -/

structure BndTableS3 where
  den : Int
  L : Int
  modeId : Nat
  pMap : K2Map V301 Int
  lxMap : K2Map E301 Int
  leMap : K2Map E301 Int
  p1Map : K2Map V301 Int
  p2Map : K2Map V301 Int
  deriving Inhabited

def BndTableS3.pv (tb : BndTableS3) (v : V301) : Int := (tb.pMap.find? v).getD 0

def BndTableS3.eLxLe (tb : BndTableS3) (ftS ftO : Nat) (vu vv : V301) (od : Int := 0) : Int × Int :=
  match edgeTagS3 tb.modeId ftS ftO vu vv od with
  | (some ek, sb) => (sb * (tb.lxMap.find? ek).getD 0, sb * (tb.leMap.find? ek).getD 0)
  | (none, _) => (0, 0)

structure CollectS3 where
  vs : K2Map V301 Unit
  es : K2Map E301 Unit
  os : K2Map V301 Unit
  deriving Inhabited

def CollectS3.addV (c : CollectS3) (v : V301) : CollectS3 :=
  match c.vs.find? v with | some _ => c | none => { c with vs := c.vs.insert v () }
def CollectS3.addO (c : CollectS3) (o : V301) : CollectS3 :=
  match c.os.find? o with | some _ => c | none => { c with os := c.os.insert o () }
def CollectS3.addE (c : CollectS3) (modeId ftS ftO : Nat) (vu vv : V301) (od : Int := 0) : CollectS3 :=
  match edgeTagS3 modeId ftS ftO vu vv od with
  | (some ek, _) => match c.es.find? ek with | some _ => c | none => { c with es := c.es.insert ek () }
  | (none, _) => c

structure K2PoolS3 where
  den : Int
  fIdxMap : K2Map FaceKey Nat
  fList : Array FaceKey
  bIdxMap : K2Map BndKeyInt Nat
  bList : Array BndKeyInt
  deriving Inhabited

def K2PoolS3.empty (den : Int) : K2PoolS3 :=
  ⟨den, K2Map.empty 1024, #[], K2Map.empty 512, #[]⟩

def sortFace3S3 (a b c : Int × Int × Int) : Int × Int × Int × Int × Int × Int × Int × Int × Int :=
  let le3 (x y : Int × Int × Int) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 ≤ y.2.2)))
  let (x0, x1) := if le3 a b then (a, b) else (b, a)
  let (x1, x2) := if le3 x1 c then (x1, c) else (c, x1)
  let (x0, x1) := if le3 x0 x1 then (x0, x1) else (x1, x0)
  (x0.1, x0.2.1, x0.2.2, x1.1, x1.2.1, x1.2.2, x2.1, x2.2.1, x2.2.2)

abbrev TermSpecS3 := Array Nat × Array Nat × Int
@[inline] def mergeTmS3 (a b : TermSpecS3) : TermSpecS3 := (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 + b.2.2)

structure TBS3 where
  modeId : Nat
  den : Int
  collectOnly : Bool
  tb : BndTableS3
  coll : CollectS3
  pool : K2PoolS3
  deriving Inhabited

def TBS3.evalF (st : TBS3) (v0 v1 v2 : V301)
    (ft0S ft0O : Nat) (e0u e0v : V301) (od0 : Int)
    (ft1S ft1O : Nat) (e1u e1v : V301) (od1 : Int)
    (ft2S ft2O : Nat) (e2u e2v : V301) (od2 : Int) : TermSpecS3 × TBS3 :=
  if st.collectOnly then
    let c0 := st.coll.addV v0 |>.addV v1 |>.addV v2
    let c1 := c0.addE st.modeId ft0S ft0O e0u e0v od0
    let c2 := c1.addE st.modeId ft1S ft1O e1u e1v od1
    let c3 := c2.addE st.modeId ft2S ft2O e2u e2v od2
    ((#[], #[], 0), { st with coll := c3 })
  else
    let p0 := st.tb.pv v0; let p1 := st.tb.pv v1; let p2 := st.tb.pv v2
    let e0 := st.tb.eLxLe ft0S ft0O e0u e0v od0
    let e1 := st.tb.eLxLe ft1S ft1O e1u e1v od1
    let e2 := st.tb.eLxLe ft2S ft2O e2u e2v od2
    let c := min p0 (min p1 p2)
    let (a0, a1, a2, b0, b1, b2, c0, c1, c2) :=
      sortFace3S3 (p0 - c, e0.1, e0.2) (p1 - c, e1.1, e1.2) (p2 - c, e2.1, e2.2)
    let fk : FaceKey := ⟨st.den, a0, a1, a2, b0, b1, b2, c0, c1, c2⟩
    match st.pool.fIdxMap.find? fk with
    | some idx => ((#[idx], #[], c), st)
    | none =>
      let idx := st.pool.fList.size
      let pl := { st.pool with fIdxMap := st.pool.fIdxMap.insert fk idx, fList := st.pool.fList.push fk }
      ((#[idx], #[], c), { st with pool := pl })

def TBS3.evalB (st : TBS3) (oa ob : V301) : TermSpecS3 × TBS3 :=
  if st.collectOnly then
    let c0 := st.coll.addV oa |>.addV ob |>.addO oa |>.addO ob
    let c1 := c0.addE st.modeId 4 0 oa ob 0
    ((#[], #[], 0), { st with coll := c1 })
  else
    let pi := st.tb.pv oa; let pj := st.tb.pv ob
    let (lx, le) := st.tb.eLxLe 4 0 oa ob 0
    let c := min pi pj
    let bk : BndKeyInt :=
      ⟨st.den, st.tb.L + c, pi - c, pj - c, lx, le,
       (st.tb.p1Map.find? oa).getD 0, (st.tb.p1Map.find? ob).getD 0,
       (st.tb.p2Map.find? oa).getD 0, (st.tb.p2Map.find? ob).getD 0,
       0, 0, false⟩
    match st.pool.bIdxMap.find? bk with
    | some idx => ((#[], #[idx], -c), st)
    | none =>
      let idx := st.pool.bList.size
      let pl := { st.pool with bIdxMap := st.pool.bIdxMap.insert bk idx, bList := st.pool.bList.push bk }
      ((#[], #[idx], -c), { st with pool := pl })

def collectKeysS3 {α : Type} (m : K2Map α Unit) : List α :=
  m.buckets.foldl (fun acc ent => match ent with | some (k, _) => k :: acc | none => acc) []

/-- Exact DP graph builder for one `(skel, table)` pair — handles BOTH Engine 0 (`M1`/`M2d`,
    `BH`/`Z`) AND Engine 3 (`EAR_OWIDE`/`EAR_OPORT`). When `st0.collectOnly = true`, collects
    canonical `(V_u, E_u, O_u)`. -/
def buildDPGraphS3 (sk : SkelS3) (gMax : Nat) (isZMode : Bool) (st0 : TBS3) :
    TermSpecS3 × List (Nat × Nat) × Array (Array (Option TermSpecS3)) ×
    Array (K2Map (Array Int) TermSpecS3) × (Nat × Nat × Nat → TermSpecS3) × TBS3 :=
  let meta_ := mkSkelMetaS3 sk st0.modeId
  let K := sk.K
  let states := statesForModeS3 isZMode st0.modeId gMax
  let gLo := if isZMode then 0 else 1
  -- Fixed term (L + deep vertices + DDD faces)
  let st1 := (List.range sk.d).foldl (fun s dj =>
    if s.collectOnly then { s with coll := s.coll.addV (meta_.dv.getD dj default) } else s) st0
  let fixedPi : Int :=
    if st1.collectOnly then 0
    else -2 * st1.tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * st1.tb.pv (meta_.dv.getD dj default)) 0
  let (fixedTm, st2) := sk.dddEdgeNbrs.foldl (fun (tm, s) (d0, d1, d2, f12, f20, f01) =>
    let v0 := meta_.dv.getD d0 default; let v1 := meta_.dv.getD d1 default; let v2 := meta_.dv.getD d2 default
    let (tf, s') := s.evalF v0 v1 v2 1 f12 v1 v2 0 1 f20 v2 v0 0 1 f01 v0 v1 0
    (mergeTmS3 tm tf, s')) ((#[], #[], fixedPi), st1)
  -- Node terms (S_i + SDD faces + internal SOO fan for g >= 3)
  let (nodeW, st3) := (List.range K).foldl (fun (arr, s) i =>
    let gStart := if meta_.isEar && i == meta_.fm then 1 else gLo
    let (row, s') := (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
      if g < gStart then (rw.push none, sx)
      else
        let vsi := meta_.sv i g
        let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
        let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
        let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
          let vu := meta_.dv.getD du default; let vv := meta_.dv.getD dvi default
          let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
          (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
        let (t2, sz) :=
          if g ≥ 3 then
            let mids := (List.range (g - 1)).map fun m =>
              meta_.o3 i (if m > 0 then 1 else 0) (if m < g - 2 then 1 else 0)
            (List.range (g - 2)).foldl (fun (t0, sr) k =>
              let oa := mids.getD k default; let ob := mids.getD (k + 1) default
              let (tb1, sr1) := sr.evalB oa ob
              let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
              (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
          else (t1, sy)
        (rw.push (some t2), sz)) (#[], s)
    (arr.push row, s')) (#[], st2)
  -- Transition terms on ring edge (i, (i+1)%K)
  let (transW, st4) := (List.range K).foldl (fun (arr, s) i =>
    let iprev := (i + K - 1) % K; let inext := (i + 1) % K
    let skipDss := meta_.isEar && (i == meta_.fu || i == meta_.fm)
    let (mp, s') := states.foldl (fun (m0, sA) sc =>
      let (gi, ti) := sc
      if meta_.isEar && i == meta_.fm && gi == 0 then (m0, sA)
      else
        let vsi := meta_.sv i gi
        (nextStatesS3 isZMode sA.modeId gMax sc).foldl (fun (m1, sB) sn =>
          let (gn, tn) := sn
          if meta_.isEar && inext == meta_.fm && gn == 0 then (m1, sB)
          else
            let vsn := meta_.sv inext gn
            let oR :=
              if gi == 0 then meta_.oWide (Int.ofNat ((ti >>> 1) &&& 1)) (Int.ofNat (ti &&& 1))
              else if gn == 0 then meta_.oWide (Int.ofNat ((tn >>> 1) &&& 1)) (Int.ofNat (tn &&& 1))
              else meta_.o4 i (if gi ≥ 2 then 1 else 0) (if gn ≥ 2 then 1 else 0)
            let ftIn := meta_.ssoInnerFt.getD i 2
            let (tSso, s1) := sB.evalF vsi oR vsn
              5 (if gn ≥ 1 then 4 else 5) oR vsn 0
              5 ftIn vsn vsi 0
              5 (if gi ≥ 1 then 4 else 5) vsi oR 0
            let (tFlapL, s2) :=
              if gi == 1 then
                let oL :=
                  if !isZMode then meta_.o4 iprev (Int.ofNat ti) 0
                  else if s1.modeId == 4 then (if ti ≤ 1 then meta_.o4 iprev (Int.ofNat ti) 0 else meta_.oWide 0 0)
                  else (if ti ≤ 1 then meta_.o4 iprev (Int.ofNat ti) 0 else meta_.oWide (Int.ofNat (ti - 2)) 0)
                let (tb1, sa) := s1.evalB oL oR
                let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
                (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
              else if gi ≥ 2 then
                let o3l := meta_.o3 i (if gi ≥ 3 then 1 else 0) 0
                let (tb1, sa) := s1.evalB o3l oR
                let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
                (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
              else (tSso, s1)
            let (tFlap, s3) :=
              if gn ≥ 2 then
                let o3f := meta_.o3 inext 0 (if gn ≥ 3 then 1 else 0)
                let (tb1, sa) := s2.evalB oR o3f
                let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
                (mergeTmS3 tFlapL (mergeTmS3 tb1 tf1), sb)
              else (tFlapL, s2)
            let (tTot, s4) :=
              if skipDss then (tFlap, s3)
              else match meta_.dssAtFull.getD i none with
                | none => (tFlap, s3)
                | some u =>
                  let dvj := meta_.dv.getD (sk.dssDeep.getD u 0) default
                  let ls := sk.dssLeftIsSdd.getD u false
                  let rs := sk.dssRightIsSdd.getD u false
                  let (tf, sa) := s3.evalF vsi vsn dvj
                    2 (if rs then 3 else 2) vsn dvj (meta_.dssOdR.getD u 0)
                    2 (if ls then 3 else 2) dvj vsi (meta_.dssOdL.getD u 0)
                    2 5 vsi vsn 0
                  (mergeTmS3 tFlap tf, sa)
            let key : Array Int := #[Int.ofNat gi, Int.ofNat ti, Int.ofNat gn, Int.ofNat tn]
            (m1.insert key tTot, s4)) (m0, sA)) (K2Map.empty 128, s)
    (arr.push mp, s')) (#[], st3)
  -- Fixed-ear core faces: DSS(fu, fv, D) + SSS(fu, fm, fv)
  let (earCoreMap, st5) :=
    if !meta_.isEar then (K2Map.empty 4, st4)
    else
      let dj := meta_.dv.getD (sk.dssDeep.getD meta_.rep 0) default
      let ls := sk.dssLeftIsSdd.getD meta_.rep false
      let rs := sk.dssRightIsSdd.getD meta_.rep false
      (List.range (gMax + 1)).foldl (fun (mp, s) gf =>
        let vsu := meta_.sv meta_.fu gf
        (List.range gMax).foldl (fun (m1, s1) gm0 =>
          let gm := gm0 + 1
          let vsm := meta_.sv meta_.fm gm
          (List.range (gMax + 1)).foldl (fun (m2, s2) gv =>
            let vsv := meta_.sv meta_.fv gv
            let (t1, sa) := s2.evalF vsu vsv dj
              2 (if rs then 3 else 2) vsv dj (meta_.dssOdR.getD meta_.rep 0)
              2 (if ls then 3 else 2) dj vsu (meta_.dssOdL.getD meta_.rep 0)
              2 6 vsu vsv 0
            let (t2, sb) := sa.evalF vsu vsm vsv 6 5 vsm vsv 0 6 2 vsv vsu 0 6 5 vsu vsm 0
            let key : Array Int := #[Int.ofNat gf, Int.ofNat gm, Int.ofNat gv]
            (m2.insert key (mergeTmS3 t1 t2), sb)) (m1, s1)) (mp, s)) (K2Map.empty 128, st4)
  let earCoreLookup := fun (gf, gm, gv) =>
    (earCoreMap.find? #[Int.ofNat gf, Int.ofNat gm, Int.ofNat gv]).getD (#[], #[], 0)
  (fixedTm, states, nodeW, transW, earCoreLookup, st5)

/-! ### 4. Constraint Compilation, Direct `word_in` Check, & `FixedSkeletonDPCert` Check -/

structure CompiledConstraintsS3 where
  contradiction : Bool
  gLo : Nat
  gHi : Nat
  posLo : Array Nat
  posHi : Array Nat
  reqHasZero : Option Bool
  reqDegS5 : Option Bool
  reqNonportZ : Option Bool
  reqMaxG2 : Option Bool
  reqNoOrd00 : Option Bool
  reqNoOrd000 : Option Bool
  wordIn : Option (List (List Nat))
  exclWords : List (List Nat)
  deriving Inhabited

def compileConstraintsS3 (dom : DomainSpec) (sk : SkelS3) (sid : Nat)
    (constraints : List (WordPred × Bool)) : CompiledConstraintsS3 :=
  let gLo0 := match dom.regime with | .bh => 1 | _ => 0
  let init : CompiledConstraintsS3 := {
    contradiction := false, gLo := gLo0, gHi := dom.gMax,
    posLo := Array.replicate dom.K gLo0, posHi := Array.replicate dom.K dom.gMax,
    reqHasZero := match dom.regime with | .z => some true | .bh => some false | .all => none,
    reqDegS5 := none, reqNonportZ := none, reqMaxG2 := none,
    reqNoOrd00 := none, reqNoOrd000 := none, wordIn := none, exclWords := []
  }
  let c1 := constraints.foldl (fun c (pred, want) =>
    match pred with
    | .skInSet sids => if sids.contains sid == want then c else { c with contradiction := true }
    | .hasZero =>
      let bad := match c.reqHasZero with | some w => w != want | none => false
      { c with reqHasZero := some want, contradiction := c.contradiction || bad }
    | .degS5 =>
      let bad := match c.reqDegS5 with | some w => w != want | none => false
      { c with reqDegS5 := some want, contradiction := c.contradiction || bad }
    | .hasNonportZ =>
      let bad := match c.reqNonportZ with | some w => w != want | none => false
      { c with reqNonportZ := some want, contradiction := c.contradiction || bad }
    | .br1MaxG2 =>
      let bad := match c.reqMaxG2 with | some w => w != want | none => false
      { c with reqMaxG2 := some want, contradiction := c.contradiction || bad }
    | .noOrd00 =>
      let bad := match c.reqNoOrd00 with | some w => w != want | none => false
      { c with reqNoOrd00 := some want, contradiction := c.contradiction || bad }
    | .noOrd000 =>
      let bad := match c.reqNoOrd000 with | some w => w != want | none => false
      { c with reqNoOrd000 := some want, contradiction := c.contradiction || bad }
    | .wordInSet ws =>
      if want then
        let wi := match c.wordIn with
          | none => ws
          | some cur => cur.filter (fun w => ws.contains w)
        { c with wordIn := some wi, contradiction := c.contradiction || wi.isEmpty }
      else
        { c with exclWords := c.exclWords ++ ws }
    | .posGe pos thr =>
      if want then
        { c with posLo := c.posLo.set! pos (max (c.posLo.getD pos 0) thr) }
      else
        { c with posHi := c.posHi.set! pos (min (c.posHi.getD pos dom.gMax) (thr - 1)) }) init
  let gLo := if c1.reqHasZero == some false then max c1.gLo 1 else c1.gLo
  let gHi := if c1.reqMaxG2 == some true then min c1.gHi 2 else c1.gHi
  let posLo := (List.range dom.K).toArray.map fun i =>
    let x := max gLo (c1.posLo.getD i 0)
    if sk.cSS == 1 && sk.ears.any (fun (_, fm) => fm == i) then max x 1 else x
  let posHi := (List.range dom.K).toArray.map fun i => min gHi (c1.posHi.getD i dom.gMax)
  let badPos := anyIdx dom.K fun i => posHi.getD i 0 < posLo.getD i 0
  let hasOrd := sk.hShell.any (· == 3)
  let badOrd := (c1.reqDegS5 == some true && !hasOrd) || (c1.reqNonportZ == some true && !hasOrd)
  let badZ := (c1.reqMaxG2 == some false && dom.gMax < 3) || (c1.reqNonportZ == some true && c1.reqHasZero == some false)
  let (wiFinal, exFinal, badWi) :=
    match c1.wordIn with
    | some wi =>
      let filt := wi.filter fun w => !c1.exclWords.contains w
      (some filt, [], filt.isEmpty)
    | none =>
      (none, c1.exclWords, false)
  { c1 with
    gLo, gHi, posLo, posHi, wordIn := wiFinal, exclWords := exFinal,
    contradiction := c1.contradiction || (gHi < gLo) || badPos || badOrd || badZ || badWi }

def evalTermS3 (den : Int) (faceB bndB : Array Int) (tm : TermSpecS3) : Int :=
  let fs := (sumBoundIdxsArr faceB tm.1).getD 0
  let bs := (sumBoundIdxsArr bndB tm.2.1).getD 0
  fs + bs + (if tm.2.2 == 0 then 0 else upperPiRat tm.2.2 den)

def evalWordOneTableS3 (den : Int) (K : Nat) (isZMode : Bool) (modeId gMax : Nat)
    (faceB bndB : Array Int)
    (fixedTm : TermSpecS3) (states : List (Nat × Nat))
    (nodeW : Array (Array (Option TermSpecS3)))
    (transW : Array (K2Map (Array Int) TermSpecS3))
    (w : List Nat) : Option Int :=
  let fv := evalTermS3 den faceB bndB fixedTm
  let wArr := w.toArray
  let g0 := wArr.getD 0 0
  let nwAt (i : Nat) (g : Nat) : Int :=
    match (nodeW.getD i #[]).getD g none with
    | some tm => evalTermS3 den faceB bndB tm
    | none => 0
  let best := states.foldl (fun (acc : Option Int) s0 =>
    if s0.1 != g0 then acc
    else
      let cur0 : List ((Nat × Nat) × Int) := [(s0, fv + nwAt 0 g0)]
      let curFin := (List.range (K - 1)).foldl (fun cur i =>
        let gn := wArr.getD (i + 1) 0
        let twI := transW.getD i (K2Map.empty 4)
        let nwN := nwAt (i + 1) gn
        cur.foldl (fun nxt (sc, val) =>
          (nextStatesS3 isZMode modeId gMax sc).foldl (fun nx sn =>
            if sn.1 != gn then nx
            else
              let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
              match twI.find? key with
              | none => nx
              | some tm =>
                let nv := val + evalTermS3 den faceB bndB tm + nwN
                if nx.any (fun (st, _) => st == sn) then
                  nx.map (fun (st, ov) => if st == sn then (st, max ov nv) else (st, ov))
                else (sn, nv) :: nx) nxt) []) cur0
      let twL := transW.getD (K - 1) (K2Map.empty 4)
      curFin.foldl (fun a2 (sc, val) =>
        let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat s0.1, Int.ofNat s0.2]
        match twL.find? key with
        | none => a2
        | some tm =>
          let tot := val + evalTermS3 den faceB bndB tm
          match a2 with | none => some tot | some ov => some (max ov tot)) acc) none
  best

def evalPoolOnlineS3 (pool : K2PoolS3) (uNum uDen : Int) (memo : K2Memo) (tolOrd tolCut : Int) :
    Option (Array Int × Array Int × K2Memo) := do
  let (fb, m1) ← pool.fList.foldlM (fun (arr, m) fk => do
    let (v, m') ← m.getOrEvalFace fk tolOrd
    some (arr.push v, m')) (#[], memo)
  let (bb, m2) ← pool.bList.foldlM (fun (arr, m) bk => do
    let (v, m') ← m.getOrEvalBndInt uNum uDen bk tolOrd tolCut
    some (arr.push v, m')) (#[], m1)
  some (fb, bb, m2)

def mkBndTableS3 (den L : Int) (modeId : Nat)
    (Vu : Array V301) (Eu : Array E301) (Ou : Array V301)
    (pa lxa lea p1a p2a : Array Int) : BndTableS3 :=
  let fillV (ks : Array V301) (vs : Array Int) : K2Map V301 Int :=
    (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0)) (K2Map.empty (max 32 ks.size))
  let fillE (ks : Array E301) (vs : Array Int) : K2Map E301 Int :=
    (List.range ks.size).foldl (fun mp i => mp.insert (ks.getD i default) (vs.getD i 0)) (K2Map.empty (max 32 ks.size))
  { den, L, modeId, pMap := fillV Vu pa, lxMap := fillE Eu lxa, leMap := fillE Eu lea,
    p1Map := fillV Ou p1a, p2Map := fillV Ou p2a }

def mergeTableTermsArr (tms : List TermSpecS3) : Array TableTermSpec :=
  (tms.map fun t => ⟨t.1, t.2.1, t.2.2⟩).toArray

def checkOneLeafSidS3 (bun : DPBundleS3) (dom : DomainSpec) (sk : SkelS3) (sid : Nat)
    (ob : LeafObligation) (resolved : List (BndTableS3 × Nat × PriceTableDiff × MotherPriceTable))
    (memo : K2Memo) (tolOrd tolCut : Int) : Option (Bool × K2Memo) := do
  let cs := compileConstraintsS3 dom sk sid ob.constraints
  if cs.contradiction then some (true, memo)
  else
    let kTables := resolved.length
    let isEar := sk.cSS == 1
    let modeId0 := (resolved.head?.map (·.1.modeId)).getD 4
    if isEar && modeId0 == 6 && dom.regime != .bh then return (false, memo)
    if !isEar && dom.regime == .all && modeId0 != 4 then return (false, memo)
    let isZMode := if isEar then modeId0 != 6 else (dom.regime == .z)
    let initPool := K2PoolS3.empty bun.den
    -- Build DP graphs for all kTables sharing one K2PoolS3
    let (graphs, finPool) := resolved.foldl (fun (gs, pl) (tb, _, _, _) =>
      let st0 : TBS3 := { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
                          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl }
      let (fv, sts, nw, tw, ec, stEnd) := buildDPGraphS3 sk dom.gMax isZMode st0
      (gs ++ [(tb.modeId, fv, sts, nw, tw, ec)], stEnd.pool)) ([], initPool)
    let (faceB, bndB, memo1) ← evalPoolOnlineS3 finPool bun.uNum bun.uDen memo tolOrd tolCut
    let (_, fixedTms0, states, _, _, _) := graphs.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))
    let _ := fixedTms0
    match cs.wordIn with
    | some words =>
      if isEar then return (false, memo)
      -- Direct word-check loop over exact `word_in` words (supports kTables ∈ {1, 2, 3})
      let okAll := words.all fun w =>
        graphs.any fun (mId, fv, sts, nw, tw, _) =>
          match evalWordOneTableS3 bun.den dom.K isZMode mId dom.gMax faceB bndB fv sts nw tw w with
          | some v => v < 0
          | none => false
      some (okAll, memo1)
    | none =>
      if !checkExclCaps cs.exclWords ob.k5ExclWords then none
      else
        let stateArr := states.toArray
        let stIdx (sc : Nat × Nat) : Nat :=
          match states.findIdx? (· == sc) with | some k => k | none => 0
        let motherTables := (resolved.map (·.2.2.2)).toArray
        let tableDiffs := (resolved.zipIdx.map fun (r, idx) => (idx, r.2.2.1)).toArray
        let regKind : RegimeKind :=
          match dom.regime with | .all => .all | .bh => .bh | .z => .z
        if !isEar then
          -- Engine 0 (`d4_fixed4`): single `checkFixedSkeletonDPBucketed` call.
          let isOrd := sk.hShell.map (· == 3)
          let startStates := (List.range stateArr.size).foldl (fun acc idx =>
            let sc := stateArr.getD idx (0, 0)
            if cs.posLo.getD 0 0 ≤ sc.1 && sc.1 ≤ cs.posHi.getD 0 dom.gMax && sc.1 ≤ dom.B then
              acc.push (idx, sc.1)
            else acc) #[]
          let stepEdges := (List.range dom.K).toArray.map fun i =>
            let edges := states.foldl (fun acc sc =>
              let mode0 := (graphs.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1
              (nextStatesS3 isZMode mode0 dom.gMax sc).foldl (fun a2 sn =>
                let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
                let tms := graphs.map fun (_, _, _, nw, tw, _) =>
                  let eTm := ((tw.getD i (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                  if i == dom.K - 1 then eTm
                  else
                    let nTm := ((nw.getD (i + 1) #[]).getD sn.1 none).getD (#[], #[], 0)
                    mergeTmS3 eTm nTm
                let n0 :=
                  if i == 0 then
                    let nTm0 := ((graphs.headD (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).2.2.2.1.getD 0 #[]).getD sc.1 none
                    nTm0
                  else none
                let _ := n0
                let ed : DPTransEdge := {
                  srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
                  srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                  isCutStep := false, isCapStep := false, capBAdd := 0, earCarryG := 0,
                  tableTerms := mergeTableTermsArr tms
                }
                ed :: a2) acc) []
            edges.toArray
          -- Add node 0 term into fixedTerms (depends only on start state s0!)
          let ok := startStates.all fun (idx, g0) =>
            let ftWithN0 := mergeTableTermsArr (graphs.map fun (_, fv, _, nw, _, _) =>
              match (nw.getD 0 #[]).getD g0 none with
              | some nt => mergeTmS3 fv nt
              | none => fv)
            let dpCert : FixedSkeletonDPCert := {
              schemaMode := .k3Engine0 regKind dom.d
              nTarget := dom.nTarget, BFull := dom.B, K := dom.K, d := dom.d, den := bun.den,
              kTables,
              filter := {
                K := dom.K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
                c2Flag := false, e1Flag := false, psiMode := .off,
                posLo := cs.posLo, posHi := cs.posHi, isOrd, earFu := [], earFm := [],
                reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
                reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
                exclWords := cs.exclWords
              }
              startStates := #[(idx, g0)]
              motherTables, tableDiffs, faceBounds := faceB, bndBounds := bndB,
              fixedTerms := ftWithN0, stepEdges
            }
            checkFixedSkeletonDPBucketed dpCert
          some (ok, memo1)
        else
          -- Engine 3 (`FIXED_EAR`, `c_SS = 1`): rotate ring to start at `fu`, add `earCoreW(gFu, gm, gv)` at `t = 1`.
          let meta_ := mkSkelMetaS3 sk (graphs.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1
          let K := dom.K
          let ring := Array.ofFn fun t : Fin K => (meta_.fu + t.val) % K
          let isOrdRot := Array.ofFn fun t : Fin K => sk.hShell.getD (ring.getD t.val 0) 0 == 3
          let posLoRot := Array.ofFn fun t : Fin K => cs.posLo.getD (ring.getD t.val 0) 0
          let posHiRot := Array.ofFn fun t : Fin K => cs.posHi.getD (ring.getD t.val 0) dom.gMax
          let exclRot := cs.exclWords.map fun w =>
            let wa := w.toArray
            (List.range K).map fun t => wa.getD (ring.getD t 0) 0
          let earFmRot := (List.range K).filter fun t => ring.getD t 0 == meta_.fm
          let startStates := (List.range stateArr.size).foldl (fun acc idx =>
            let sc := stateArr.getD idx (0, 0)
            if posLoRot.getD 0 0 ≤ sc.1 && sc.1 ≤ posHiRot.getD 0 dom.gMax && sc.1 ≤ dom.B then
              acc.push (idx, sc.1)
            else acc) #[]
          let mkStepsForGFu (gFu : Nat) : Array (Array DPTransEdge) :=
            (List.range K).toArray.map fun t =>
              let pCur := ring.getD t 0
              let pNxt := ring.getD ((t + 1) % K) 0
              let mode0 := (graphs.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1
              let edges := states.foldl (fun acc sc =>
                if pCur == meta_.fm && sc.1 == 0 then acc
                else
                  (nextStatesS3 isZMode mode0 dom.gMax sc).foldl (fun a2 sn =>
                    if pNxt == meta_.fm && sn.1 == 0 then a2
                    else
                      let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
                      let tms := graphs.map fun (_, _, _, nw, tw, ec) =>
                        let eTm := ((tw.getD pCur (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                        if t == K - 1 then eTm
                        else
                          let nTm := ((nw.getD pNxt #[]).getD sn.1 none).getD (#[], #[], 0)
                          let base := mergeTmS3 eTm nTm
                          if t == 1 then mergeTmS3 base (ec (gFu, sc.1, sn.1)) else base
                      let ed : DPTransEdge := {
                        srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
                        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                        isCutStep := false, isCapStep := false, capBAdd := 0,
                        earCarryG := if t == 1 then gFu else 0,
                        tableTerms := mergeTableTermsArr tms
                      }
                      ed :: a2) acc) []
              edges.toArray
          let ok := startStates.all fun (idx, g0) =>
            let ftWithN0 := mergeTableTermsArr (graphs.map fun (_, fv, _, nw, _, _) =>
              match (nw.getD ring[0]! #[]).getD g0 none with
              | some nt => mergeTmS3 fv nt
              | none => fv)
            let dpCert : FixedSkeletonDPCert := {
              schemaMode := .k3Engine3 regKind dom.d
              nTarget := dom.nTarget, BFull := dom.B, K, d := dom.d, den := bun.den,
              kTables,
              filter := {
                K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
                c2Flag := false, e1Flag := false, psiMode := .off,
                posLo := posLoRot, posHi := posHiRot, isOrd := isOrdRot, earFu := [0], earFm := earFmRot,
                reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
                reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
                exclWords := exclRot
              }
              startStates := #[(idx, g0)]
              motherTables, tableDiffs, faceBounds := faceB, bndBounds := bndB,
              fixedTerms := ftWithN0, stepEdges := mkStepsForGFu g0
            }
            checkFixedSkeletonDPBucketed dpCert
          some (ok, memo1)

/-! ### 5. Top-Level Bundle Verifiers (`checkK3Schema3BundleWithMemo` / `FromArray`) -/

def checkK3Schema3BundleWithMemo (dpData ptreeData : Array Int)
    (skelBank : K2Map (Array Int) SkelS3) (memo0 : K2Memo)
    (tolOrd : Int := S / 50000) (tolCut : Int := S / 50000) :
    Option (Nat × Nat × K2Memo) := do
  let bun ← decodeDPBundleS3 dpData
  let ptb ← decodePartitionTreeBundle ptreeData
  let dom := ptb.dom
  if bun.nTarget != dom.nTarget || bun.B != dom.B || bun.K != dom.K ||
     bun.d != dom.d || bun.gMax != dom.gMax || bun.cSS != dom.cSS ||
     bun.uNum != 218039432 || bun.uDen != 1000000000 || bun.den ≤ 0 then none
  else
    let obs ← validatePartitionTree dom ptb.nLeaves ptb.tree
    -- Build canonical (Vu, Eu, Ou) per base table
    let mut btUniv : Array (Array V301 × Array E301 × Array V301) := #[]
    for bt in bun.baseTables do
      let uSids := if bt.tag == 3 then bt.refSids else dom.sids.toArray
      let isZMode := if bt.modeId == 4 || bt.modeId == 5 then true else dom.regime == .z
      let initSt : TBS3 := {
        modeId := bt.modeId, den := bun.den, collectOnly := true,
        tb := ⟨bun.den, 0, bt.modeId, K2Map.empty 4, K2Map.empty 4, K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩,
        coll := ⟨K2Map.empty 256, K2Map.empty 512, K2Map.empty 256⟩,
        pool := K2PoolS3.empty bun.den
      }
      let finSt := uSids.foldl (fun s sid =>
        let sk := (skelBank.find? #[Int.ofNat dom.K, Int.ofNat dom.d, Int.ofNat dom.cSS, Int.ofNat sid]).getD default
        (buildDPGraphS3 sk dom.gMax isZMode s).2.2.2.2.2) initSt
      let Vu := sortDedupOrd (collectKeysS3 finSt.coll.vs)
      let Eu := sortDedupOrd (collectKeysS3 finSt.coll.es)
      let Ou := sortDedupOrd (collectKeysS3 finSt.coll.os)
      if bt.p.size != Vu.size || bt.lx.size != Eu.size || bt.le.size != Eu.size ||
         bt.p1.size != Ou.size || bt.p2.size != Ou.size then none
      btUniv := btUniv.push (Vu, Eu, Ou)
    -- Index DP leaves by leafId
    let leafMap := bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf =>
      m.insert #[Int.ofNat lf.leafId] lf) (K2Map.empty (max 32 (bun.leaves.size * 2)))
    let mut memo := memo0
    let mut nChecked := 0
    for ob in obs do
      match ob.kind with
      | .active lid =>
        match leafMap.find? #[Int.ofNat lid] with
        | none => pure () -- LEAF_MODE_PHYS handled by PhysPart00
        | some lf =>
          if lf.refs.isEmpty || 3 < lf.refs.size then none
          -- Resolve all table refs for this leaf
          let mut resolved : List (BndTableS3 × Nat × PriceTableDiff × MotherPriceTable) := []
          for ref in lf.refs do
            if bun.baseTables.size ≤ ref.bid then none
            let bt := bun.baseTables.getD ref.bid default
            let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
            let pa' ← applySparseDelta bt.p ref.sp
            let lxa' ← applySparseDelta bt.lx ref.slx
            let lea' ← applySparseDelta bt.le ref.sle
            let p1a' ← applySparseDelta bt.p1 ref.sp1
            let p2a' ← applySparseDelta bt.p2 ref.sp2
            let tb := mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a'
            let mt : MotherPriceTable := ⟨bt.L, bt.p, bt.lx, bt.le, bt.p1, bt.p2, #[]⟩
            let df : PriceTableDiff := ⟨ref.dL, ref.sp, ref.slx, ref.sle, ref.sp1, ref.sp2, []⟩
            resolved := resolved ++ [(tb, ref.bid, df, mt)]
          for sid in ob.sids do
            let sk ← skelBank.find? #[Int.ofNat dom.K, Int.ofNat dom.d, Int.ofNat dom.cSS, Int.ofNat sid]
            let (ok, memo') ← checkOneLeafSidS3 bun dom sk sid ob resolved memo tolOrd tolCut
            if !ok then none
            memo := memo'
          nChecked := nChecked + 1
      | _ => pure ()
    if nChecked != bun.leaves.size then none
    some (bun.pi, nChecked, memo)

def checkK3Schema3BundleFromArray (dpData ptreeData skelData : Array Int) : Bool :=
  match decodeSkelBankS3 skelData with
  | none => false
  | some sb => (checkK3Schema3BundleWithMemo dpData ptreeData sb (K2Memo.empty 4096 2048)).isSome

end VoronoiK3Leaves

end DiskCovering.N30.Lower.NativeKernel
