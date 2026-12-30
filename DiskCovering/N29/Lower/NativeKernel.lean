module

@[expose] public section

/-!
Pure `Init`-only computational kernels for N29 lower-bound certificates.
Placed in its own precompiled `[[lean_lib]]` (`N29Native`) with zero
`DiskCovering` or `Mathlib` dependencies so Lake compiles only this module
to a native shared library across macOS, Linux, and Windows.
-/

namespace DiskCovering.N29.Lower.NativeKernel

/-! ### 1. Exact rational arithmetic (`Q`) in pure `Init` -/

structure Q where
  num : Int
  den : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Q

def zero : Q := ⟨0, 1⟩
def one : Q := ⟨1, 1⟩

def mkNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else if n == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    if g ≤ 1 then ⟨n, d⟩
    else ⟨n.tdiv (g : Int), d / g⟩

def ofInt (n : Int) : Q := ⟨n, 1⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1⟩

def neg (a : Q) : Q := ⟨-a.num, a.den⟩

def add (a b : Q) : Q :=
  if a.den == b.den then mkNorm (a.num + b.num) a.den
  else mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def sub (a b : Q) : Q :=
  if a.den == b.den then mkNorm (a.num - b.num) a.den
  else mkNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)

def mul (a b : Q) : Q :=
  if a.num == 0 || b.num == 0 then zero
  else mkNorm (a.num * b.num) (a.den * b.den)

def div (a b : Q) : Q :=
  if b.num == 0 then zero
  else if b.num > 0 then mkNorm (a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else mkNorm (-a.num * (b.den : Int)) (a.den * b.num.natAbs)

def sq (a : Q) : Q := mul a a

def le (a b : Q) : Bool :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : Q) : Bool :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def eq (a b : Q) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

def min (a b : Q) : Q := if le a b then a else b
def max (a b : Q) : Q := if le a b then b else a
def abs (a : Q) : Q := if a.num < 0 then ⟨-a.num, a.den⟩ else a

def floor (a : Q) : Int :=
  if a.den == 0 then 0 else Int.fdiv a.num (a.den : Int)

def half (a : Q) : Q :=
  if a.num % 2 == 0 then ⟨a.num.tdiv 2, a.den⟩ else ⟨a.num, a.den * 2⟩

def mid (a b : Q) : Q := half (add a b)

/-- Zero-GCD exact rational operations (preserve `toRat` and `0 < den`). -/
@[inline] def addRaw (a b : Q) : Q :=
  if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

@[inline] def subRaw (a b : Q) : Q :=
  if a.den == b.den then ⟨a.num - b.num, a.den⟩
  else ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩

@[inline] def mulRaw (a b : Q) : Q :=
  if a.num == 0 || b.num == 0 then zero
  else ⟨a.num * b.num, a.den * b.den⟩

@[inline] def sqRaw (a : Q) : Q := mulRaw a a

@[inline] def div4Raw (a : Q) : Q :=
  if a.num == 0 then zero else ⟨a.num, a.den * 4⟩

end Q

structure Bounds where
  lo : Q
  hi : Q
  deriving BEq, Repr, Inhabited

namespace Bounds

def leftHalf (b : Bounds) : Bounds := ⟨b.lo, Q.mid b.lo b.hi⟩
def rightHalf (b : Bounds) : Bounds := ⟨Q.mid b.lo b.hi, b.hi⟩
def width (b : Bounds) : Q := Q.sub b.hi b.lo

def scaleLo (b : Bounds) (c : Q) : Q :=
  if c.num ≥ 0 then Q.mul c b.lo else Q.mul c b.hi

@[inline] def scaleLoRaw (b : Bounds) (c : Q) : Q :=
  if c.num ≥ 0 then Q.mulRaw c b.lo else Q.mulRaw c b.hi

def scale (b : Bounds) (c : Q) : Bounds :=
  if c.num ≥ 0 then ⟨Q.mul c b.lo, Q.mul c b.hi⟩
  else ⟨Q.mul c b.hi, Q.mul c b.lo⟩

def add (a b : Bounds) : Bounds := ⟨Q.add a.lo b.lo, Q.add a.hi b.hi⟩
def sub (a b : Bounds) : Bounds := ⟨Q.sub a.lo b.hi, Q.sub a.hi b.lo⟩

end Bounds

/-! ### 2. Compiled BigInt trigonometric Taylor, angle bisection, and integer sqrt -/

namespace Trig

def taylorFactor (sine : Bool) (n : Nat) : Nat :=
  if sine then (2 * n + 2) * (2 * n + 3) else (2 * n + 1) * (2 * n + 2)

/-- Exact integer numerator/denominator recurrence matching `IntegerRadianBounds.integerTaylor`. -/
@[noinline] def integerTaylor (sine : Bool) (xNum : Int) (xDen : Nat) : Nat → Int × Int × Int
  | 0 => if sine then (xNum, xNum, (xDen : Int)) else (1, 1, 1)
  | n + 1 =>
    let (term, sum, den) := integerTaylor sine xNum xDen n
    let xd : Int := (xDen : Int)
    let factor : Int := xd * xd * (taylorFactor sine n : Int)
    let next := -term * (xNum * xNum)
    (next, sum * factor + next, den * factor)

def radianError : Q := ⟨1, 1000000000000000000000⟩
def radianErrDen : Int := 1000000000000000000000

/-- Zero-GCD exact integer checker matching `RationalTrig.checkSinRadian` / `checkCosRadian`. -/
@[noinline] def checkTaylorInt (sine : Bool) (xNum : Int) (xDen : Nat)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) : Bool :=
  if xNum.natAbs ≤ 7 * xDen then
    let (_, sum, den) := integerTaylor sine xNum xDen 24
    let ld : Int := (loDen : Int)
    let hd : Int := (hiDen : Int)
    decide ((loNum * radianErrDen + ld) * den ≤ sum * (ld * radianErrDen) ∧
            sum * (hd * radianErrDen) ≤ (hiNum * radianErrDen - hd) * den)
  else false

/-- Zero-GCD exact integer checker matching `InverseTrigUpper.acosCheck`. -/
@[noinline] def acosCheckInt (loNum : Int) (loDen : Nat) (aNum : Int) (aDen : Nat) : Bool :=
  if (loDen : Int) ≤ loNum then decide (0 ≤ aNum)
  else decide (0 ≤ aNum ∧ 2 * aNum ≤ 3 * (aDen : Int)) &&
    checkTaylorInt false aNum aDen (-1) 1 loNum loDen

/-- Zero-GCD exact integer checker matching `InverseTrigUpper.asinCheck`. -/
@[noinline] def asinCheckInt (hiNum : Int) (hiDen : Nat) (aNum : Int) (aDen : Nat) : Bool :=
  decide (0 ≤ aNum ∧ 2 * aNum ≤ 3 * (aDen : Int)) &&
    checkTaylorInt true aNum aDen hiNum hiDen 1 1

@[noinline] def sinRadianBounds (x : Q) : Q × Q :=
  let (_, s, d) := integerTaylor true x.num x.den 24
  let approx := Q.mkNorm s d.toNat
  (Q.sub approx radianError, Q.add approx radianError)

@[noinline] def cosRadianBounds (x : Q) : Q × Q :=
  let (_, s, d) := integerTaylor false x.num x.den 24
  let approx := Q.mkNorm s d.toNat
  (Q.sub approx radianError, Q.add approx radianError)

/-- Zero-GCD lower bound `(sinRadianBounds x).1`. -/
@[noinline] def sinLoRaw (x : Q) : Q :=
  if x.num == 0 then ⟨-1, 1000000000000000000000⟩
  else
    let (_, s, d) := integerTaylor true x.num x.den 24
    ⟨s * radianErrDen - d, d.toNat * 1000000000000000000000⟩

/-- Zero-GCD upper bound `(sinRadianBounds x).2`. -/
@[noinline] def sinHiRaw (x : Q) : Q :=
  if x.num == 0 then ⟨1, 1000000000000000000000⟩
  else
    let (_, s, d) := integerTaylor true x.num x.den 24
    ⟨s * radianErrDen + d, d.toNat * 1000000000000000000000⟩

/-- Zero-GCD check `c ≤ (cosRadianBounds x).1`. -/
@[noinline] def cosLoGe (x c : Q) : Bool :=
  if x.num == 0 then
    decide (c.num * radianErrDen + (c.den : Int) ≤ (c.den : Int) * radianErrDen)
  else
    let (_, s, d) := integerTaylor false x.num x.den 24
    decide ((c.num * radianErrDen + (c.den : Int)) * d ≤ s * ((c.den : Int) * radianErrDen))

/-- Zero-GCD check `(cosRadianBounds x).2 ≤ c`. -/
@[noinline] def cosHiLe (x c : Q) : Bool :=
  if x.num == 0 then
    decide ((c.den : Int) * radianErrDen ≤ c.num * radianErrDen - (c.den : Int))
  else
    let (_, s, d) := integerTaylor false x.num x.den 24
    decide (s * ((c.den : Int) * radianErrDen) ≤ (c.num * radianErrDen - (c.den : Int)) * d)

def checkSinRadian (x lo hi : Q) : Bool :=
  checkTaylorInt true x.num x.den lo.num lo.den hi.num hi.den

def checkCosRadian (x lo hi : Q) : Bool :=
  checkTaylorInt false x.num x.den lo.num lo.den hi.num hi.den

def acosCheck (lower angle : Q) : Bool :=
  acosCheckInt lower.num lower.den angle.num angle.den

def asinCheck (upper angle : Q) : Bool :=
  asinCheckInt upper.num upper.den angle.num angle.den

def angleScale : Nat := 1000000000000
def cosScale : Nat := 1000000000000000000000000000000
def rootScale : Nat := 1000000000000000000

/-- Exact match to `TenInnerRadial.cosProposal`. -/
@[noinline] def cosProposal (x : Nat) : Int := Id.run do
  let mut term : Int := (cosScale : Int)
  let mut total : Int := (cosScale : Int)
  let xx : Int := (x : Int) * (x : Int)
  let aa : Int := (angleScale : Int) * (angleScale : Int)
  for k in [0:10] do
    term := term * xx / (aa * ((2 * k + 1 : Nat) : Int) * ((2 * k + 2 : Nat) : Int))
    if k % 2 == 0 then total := total - term else total := total + term
  return total

/-- Exact match to `TenInnerRadial.bisectAngle`. -/
@[noinline] def bisectAngle (cNum : Int) (cDen : Nat) (lo hi : Nat) : Nat → Nat
  | 0 => hi
  | k + 1 =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if cosProposal mid * (cDen : Int) ≤ cNum * (cosScale : Int)
      then bisectAngle cNum cDen lo mid k
      else bisectAngle cNum cDen mid hi k

def proposeAngle (c : Q) : Q :=
  if Q.le Q.one c then Q.zero
  else Q.mkNorm ((bisectAngle c.num c.den 0 (3 * angleScale / 2) 42 + 2 : Nat) : Int) angleScale

def approxAngle (c : Q) : Q :=
  if Q.le Q.one c then Q.zero
  else Q.mkNorm ((bisectAngle c.num c.den 0 (2 * angleScale) 42 : Nat) : Int) angleScale

@[noinline] def lowerRootNat (xNum : Int) (xDen : Nat) : Nat :=
  let rs : Int := (rootScale : Int)
  let whole := (xNum * (rs * rs) / (xDen : Int)).toNat
  Nat.sqrt whole

def lowerRoot (x : Q) : Q :=
  Q.mkNorm (lowerRootNat x.num x.den : Int) rootScale

def angleRow (T : Bounds) (R : Q) : Q × Q :=
  let r2 := Q.sq R
  let r2m1 := Q.sub r2 Q.one
  let tlo2 := Q.sq T.lo
  let thi2 := Q.sq T.hi
  let c :=
    if Q.le tlo2 r2m1 && Q.le r2m1 thi2 then
      lowerRoot (Q.sub Q.one (Q.div Q.one r2))
    else
      let ratioLo := Q.div (Q.add tlo2 r2m1) (Q.mul ⟨2, 1⟩ (Q.mul T.lo R))
      let ratioHi := Q.div (Q.add thi2 r2m1) (Q.mul ⟨2, 1⟩ (Q.mul T.hi R))
      Q.min ratioLo ratioHi
  (c, proposeAngle c)

def angleRowCheck (cosVal upper : Q) (T : Bounds) (R : Q) : Bool :=
  if !Q.lt Q.zero R || !Q.lt Q.zero T.lo then false
  else
    let rc := Q.mulRaw R cosVal
    let p := Q.max T.lo (Q.min T.hi rc)
    let slope := Q.subRaw (Q.mulRaw ⟨2, 1⟩ p) (Q.mulRaw ⟨2, 1⟩ rc)
    let c0 := Q.subRaw (Q.subRaw (Q.sqRaw R) Q.one) (Q.sqRaw p)
    let tanLo := Q.addRaw (Q.mulRaw slope T.lo) c0
    let tanHi := Q.addRaw (Q.mulRaw slope T.hi) c0
    Q.le Q.zero tanLo && Q.le Q.zero tanHi && acosCheck cosVal upper

end Trig

/-! ### 3. Compiled `SignedRoundedSchur`, `SparseNetwork`, and complex Gaussian Schur -/

namespace Schur

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

def rowTotalAux (row : Array Int) : Nat → Int
  | 0 => 0
  | k + 1 => rowTotalAux row k + row.getD k 0

def rowTotal (row : Array Int) (n : Nat) : Int :=
  rowTotalAux row n

/-- Exact match to `SignedRoundedSchur.localStep`. -/
@[noinline] def localStep (n : Nat) (t : Array (Array Int)) (p : Nat) (den : Int) :
    Array (Array Int) :=
  let pivotRow := t.getD p #[]
  let zeroRow := Array.ofFn (fun _ : Fin n => (0 : Int))
  Array.ofFn fun i : Fin n =>
    let row := t.getD i.val #[]
    let weight := row.getD p 0
    if i.val == p then zeroRow
    else if row.size == n && weight == 0 && row.getD i.val 0 == 0 then row
    else Array.ofFn fun j : Fin n =>
      if j.val == p || i.val == j.val then 0
      else
        let other := pivotRow.getD j.val 0
        if other == 0 then row.getD j.val 0
        else row.getD j.val 0 + weight * other / den

/-- Exact match to `SignedRoundedSchur.runLocal` / `runCached` / `run`. -/
@[noinline] def runLocal (n : Nat) : List Nat → Array (Array Int) → Option (Array (Array Int))
  | [], t => some t
  | p :: ps, t =>
    if p < n then
      let den := rowTotal (t.getD p #[]) n
      if 0 < den then runLocal n ps (localStep n t p den) else none
    else none

@[noinline] def tableShapeB (n : Nat) (t : Array (Array Int)) : Bool :=
  (t.size == n) && allRange n (fun i => (t.getD i #[]).size == n)

@[noinline] def wellFormedB (n : Nat) (t : Array (Array Int)) : Bool :=
  allRange n (fun i =>
    let ri := t.getD i #[]
    (ri.getD i 0 == 0) &&
    allRange n (fun j => ri.getD j 0 == (t.getD j #[]).getD i 0))

@[noinline] def supportedB (n boundary : Nat) (t : Array (Array Int)) : Bool :=
  allRange n (fun i =>
    let ri := t.getD i #[]
    allRange n (fun j =>
      if boundary ≤ i || boundary ≤ j then ri.getD j 0 == 0 else true))

@[noinline] def checkLocal (n boundary : Nat) (ps : List Nat)
    (inp out : Array (Array Int)) : Bool :=
  ((tableShapeB n inp && tableShapeB n out && wellFormedB n inp && decide (boundary ≤ n)) &&
    (match runLocal n ps inp with
     | none => false
     | some res => res == out)) &&
  supportedB n boundary out

def addEntry (rows : Array (Array Int)) (u v : Nat) (w : Int) : Array (Array Int) :=
  let ru := rows.getD u #[]
  rows.set! u (ru.set! v (ru.getD v 0 + w))

/-- O(E) sparse symmetric adjacency table builder. -/
@[noinline] def sparseTable (n : Nat) (edges : List (Nat × Nat × Int)) : Array (Array Int) :=
  edges.foldl (fun rows (u, v, w) =>
    if u != v && u < n && v < n then
      addEntry (addEntry rows u v w) v u w
    else rows) (Array.replicate n (Array.replicate n (0 : Int)))

/-- Exact match to `FifteenBridgeTrace.RunBook.Joint.Gaussian.step`. -/
@[noinline] def gaussianStep (a : Array (Array (Int × Int))) (k : Nat) :
    Option (Array (Array (Int × Int))) := Id.run do
  let d := ((a.getD k #[]).getD k (0, 0)).1
  if d ≤ 0 then return none
  let ak := a.getD k #[]
  let mut out := a
  for i in [k+1:68] do
    let (u, v) := ak.getD i (0, 0)
    let mut row := out.getD i #[]
    for j in [i:68] do
      let (x, y) := ak.getD j (0, 0)
      let (r, s) := row.getD j (0, 0)
      let re := r - (u * x + v * y) / d
      let im := if i == j then 0 else s - (u * y - v * x) / d
      row := row.set! j (re, im)
    out := out.set! i row
  return some out

@[noinline] def gaussianRun (a : Array (Array (Int × Int))) : Option (Array (Array (Int × Int))) := Id.run do
  let mut cur := a
  for k in [0:53] do
    match gaussianStep cur k with
    | none => return none
    | some nxt => cur := nxt
  return some cur

end Schur

/-! ### 4. Compiled exact-`Int` symmetric multiset & simplex evaluators -/

namespace Simplex

/-- Structural short-circuiting range check: `∀ i ∈ [lo, lo + len), p i = true`. -/
def allRangeFrom (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p lo && allRangeFrom (lo + 1) k p

/-- Checks `∀ 0 ≤ u ≤ v < n, thresh ≤ ∑ (i, j, v0, v1, v2) ∈ entries, v[count(u,v ∈ [i,j))]`. -/
@[noinline] def checkSymInt2 (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int))
    (thresh : Int) : Bool :=
  allRangeFrom 0 n fun u =>
    allRangeFrom u (n - u) fun v =>
      let acc := entries.foldl (fun s (i, j, v0, v1, v2) =>
        let c := (if i ≤ u && u < j then 1 else 0) + (if i ≤ v && v < j then 1 else 0)
        s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0
      decide (thresh ≤ acc)

/-- Checks `∀ 0 ≤ u ≤ v ≤ w < n, thresh ≤ ∑ ...`. -/
@[noinline] def checkSymInt3 (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int))
    (thresh : Int) : Bool :=
  allRangeFrom 0 n fun u =>
    allRangeFrom u (n - u) fun v =>
      allRangeFrom v (n - v) fun w =>
        let acc := entries.foldl (fun s (i, j, v0, v1, v2, v3) =>
          let c := (if i ≤ u && u < j then 1 else 0) +
                   (if i ≤ v && v < j then 1 else 0) +
                   (if i ≤ w && w < j then 1 else 0)
          s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0
        decide (thresh ≤ acc)

/-- Checks `∀ 0 ≤ u ≤ v ≤ w ≤ x < n, thresh ≤ ∑ ...`. -/
@[noinline] def checkSymInt4 (n : Nat)
    (entries : Array (Nat × Nat × Int × Int × Int × Int × Int))
    (thresh : Int) : Bool :=
  allRangeFrom 0 n fun u =>
    allRangeFrom u (n - u) fun v =>
      allRangeFrom v (n - v) fun w =>
        allRangeFrom w (n - w) fun x =>
          let acc := entries.foldl (fun s (i, j, v0, v1, v2, v3, v4) =>
            let c := (if i ≤ u && u < j then 1 else 0) +
                     (if i ≤ v && v < j then 1 else 0) +
                     (if i ≤ w && w < j then 1 else 0) +
                     (if i ≤ x && x < j then 1 else 0)
            s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2
                 else if c == 3 then v3 else v4)) 0
          decide (thresh ≤ acc)

/-- Checks `∀ u < n, v < n, thresh + mat[u][v] ≤ ∑ ...` (for `Analytic.gramPaid`). -/
@[noinline] def checkSymInt2WithMat (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int))
    (mat : Array (Array Int)) (thresh : Int) : Bool :=
  allRangeFrom 0 n fun u =>
    let rowU := mat.getD u #[]
    allRangeFrom 0 n fun v =>
      let acc := entries.foldl (fun s (i, j, v0, v1, v2) =>
        let c := (if i ≤ u && u < j then 1 else 0) + (if i ≤ v && v < j then 1 else 0)
        s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0
      decide (thresh + rowU.getD v 0 ≤ acc)

/-- Checks `∀ 0 ≤ u0 ≤ u1 ≤ u2 ≤ u3 < m, 1 ≤ corr(u0,u1,u2,u3) + ∑ (mask, t0..t4), t[count]`.
`corr` is passed as `Q.floor (baseS - (kScaled[u0] + kScaled[u1] + kScaled[u2] + kScaled[u3]))`
or exact integer ceiling bound `corrFloor`. -/
@[noinline] def checkPortQuarticSym (m : Nat)
    (entries : Array (Nat × Int × Int × Int × Int × Int))
    (baseS : Q) (kScaled : Array Q) : Bool :=
  allRangeFrom 0 m fun u0 =>
    let k0 := kScaled.getD u0 Q.zero
    let b0 := 1 <<< u0
    allRangeFrom u0 (m - u0) fun u1 =>
      let k01 := Q.add k0 (kScaled.getD u1 Q.zero)
      let b1 := 1 <<< u1
      allRangeFrom u1 (m - u1) fun u2 =>
        let k012 := Q.add k01 (kScaled.getD u2 Q.zero)
        let b2 := 1 <<< u2
        allRangeFrom u2 (m - u2) fun u3 =>
          let corr := Q.floor (Q.sub baseS (Q.add k012 (kScaled.getD u3 Q.zero)))
          let b3 := 1 <<< u3
          let acc := entries.foldl (fun s (mask, t0, t1, t2, t3, t4) =>
            let c := (if (mask &&& b0) != 0 then 1 else 0) +
                     (if (mask &&& b1) != 0 then 1 else 0) +
                     (if (mask &&& b2) != 0 then 1 else 0) +
                     (if (mask &&& b3) != 0 then 1 else 0)
            s + (if c == 0 then t0 else if c == 1 then t1 else if c == 2 then t2
                 else if c == 3 then t3 else t4)) corr
          decide (1 ≤ acc)

/-- Evaluates one 5-slot row of the blend sextic sum. -/
def evalBlendRow5 (entries : Array (Nat × Int × Int × Int × Int × Int × Int))
    (baseS : Q) (kScaled : Array Q) (a0 a1 a2 a3 a4 : Nat) : Int :=
  let kSum := Q.add (Q.add (kScaled.getD a0 Q.zero) (kScaled.getD a1 Q.zero))
              (Q.add (kScaled.getD a2 Q.zero) (Q.add (kScaled.getD a3 Q.zero) (kScaled.getD a4 Q.zero)))
  let corr := Q.floor (Q.sub baseS kSum)
  let b0 := 1 <<< a0
  let b1 := 1 <<< a1
  let b2 := 1 <<< a2
  let b3 := 1 <<< a3
  let b4 := 1 <<< a4
  entries.foldl (fun s (mask, t0, t1, t2, t3, t4, t5) =>
    let c := (if (mask &&& b0) != 0 then 1 else 0) +
             (if (mask &&& b1) != 0 then 1 else 0) +
             (if (mask &&& b2) != 0 then 1 else 0) +
             (if (mask &&& b3) != 0 then 1 else 0) +
             (if (mask &&& b4) != 0 then 1 else 0)
    s + (if c == 0 then t0 else if c == 1 then t1 else if c == 2 then t2
         else if c == 3 then t3 else if c == 4 then t4 else t5)) corr

/-- Checks `∀ 0 ≤ u0 ≤ u1 ≤ u2 ≤ u3 ≤ u4 ≤ u5 < 9, 6 ≤ ∑ h=0..5, row(u_h, delete(u, h))`. -/
@[noinline] def checkBlendSexticSym
    (allEntries : Array (Array (Nat × Int × Int × Int × Int × Int × Int)))
    (allBaseS : Array Q) (allKScaled : Array (Array Q)) : Bool :=
  allRangeFrom 0 9 fun u0 =>
    allRangeFrom u0 (9 - u0) fun u1 =>
      allRangeFrom u1 (9 - u1) fun u2 =>
        allRangeFrom u2 (9 - u2) fun u3 =>
          allRangeFrom u3 (9 - u3) fun u4 =>
            allRangeFrom u4 (9 - u4) fun u5 =>
              let s0 := evalBlendRow5 (allEntries.getD u0 #[]) (allBaseS.getD u0 Q.zero) (allKScaled.getD u0 #[]) u1 u2 u3 u4 u5
              let s1 := evalBlendRow5 (allEntries.getD u1 #[]) (allBaseS.getD u1 Q.zero) (allKScaled.getD u1 #[]) u0 u2 u3 u4 u5
              let s2 := evalBlendRow5 (allEntries.getD u2 #[]) (allBaseS.getD u2 Q.zero) (allKScaled.getD u2 #[]) u0 u1 u3 u4 u5
              let s3 := evalBlendRow5 (allEntries.getD u3 #[]) (allBaseS.getD u3 Q.zero) (allKScaled.getD u3 #[]) u0 u1 u2 u4 u5
              let s4 := evalBlendRow5 (allEntries.getD u4 #[]) (allBaseS.getD u4 Q.zero) (allKScaled.getD u4 #[]) u0 u1 u2 u3 u5
              let s5 := evalBlendRow5 (allEntries.getD u5 #[]) (allBaseS.getD u5 Q.zero) (allKScaled.getD u5 #[]) u0 u1 u2 u3 u4
              decide (6 ≤ s0 + s1 + s2 + s3 + s4 + s5)

end Simplex

/-! ### 5. Compiled exact-`Q` `RationalLDL` and `BoundaryGramResponse` -/

namespace Matrix

/-- Exact LDL factorization + check on an `n × n` `Q` matrix. -/
@[noinline] def ldlCheck (n : Nat) (A : Array (Array Q)) : Bool := Id.run do
  -- Symmetry check
  for i in [0:n] do
    let ri := A.getD i #[]
    for j in [i+1:n] do
      if !Q.eq (ri.getD j Q.zero) ((A.getD j #[]).getD i Q.zero) then return false
  let mut L : Array (Array Q) := Array.replicate n (Array.replicate n Q.zero)
  let mut D : Array Q := Array.replicate n Q.zero
  for k in [0:n] do
    let rk := L.getD k #[]
    let mut piv := (A.getD k #[]).getD k Q.zero
    for j in [0:k] do
      let lkj := rk.getD j Q.zero
      if lkj.num != 0 then
        piv := Q.sub piv (Q.mul (Q.mul lkj lkj) (D.getD j Q.zero))
    if !Q.lt Q.zero piv then return false
    D := D.set! k piv
    L := L.set! k (rk.set! k Q.one)
    for i in [k+1:n] do
      let ri := L.getD i #[]
      let mut s := (A.getD i #[]).getD k Q.zero
      for j in [0:k] do
        let lij := ri.getD j Q.zero
        let lkj := rk.getD j Q.zero
        if lij.num != 0 && lkj.num != 0 then
          s := Q.sub s (Q.mul (Q.mul lij lkj) (D.getD j Q.zero))
      L := L.set! i (ri.set! k (Q.div s piv))
  -- Exact reconstruction check: A[i][j] = ∑_{k ≤ min i j} L[i][k] * D[k] * L[j][k]
  for i in [0:n] do
    let li := L.getD i #[]
    let ai := A.getD i #[]
    for j in [0:i+1] do
      let lj := L.getD j #[]
      let mut acc := Q.zero
      for k in [0:j+1] do
        let lik := li.getD k Q.zero
        let ljk := lj.getD k Q.zero
        if lik.num != 0 && ljk.num != 0 then
          acc := Q.add acc (Q.mul (Q.mul lik (D.getD k Q.zero)) ljk)
      if !Q.eq acc (ai.getD j Q.zero) then return false
  return true

/-- Exact rational Gram elimination matching `Blend.Bank.eliminateFor` / `Mixed.Bank.elimination`. -/
@[noinline] def gramEliminate (n pivots : Nat) (lap : Array (Array Q)) :
    Array (Array Q) × Array (Q × Array Q) := Id.run do
  let mut sq := lap
  let mut factors : Array (Q × Array Q) := Array.mkEmpty pivots
  for k in [0:pivots] do
    let q := (sq.getD k #[]).getD k Q.zero
    let mut col := Array.mkEmpty n
    for i in [0:n] do
      col := col.push (Q.div ((sq.getD i #[]).getD k Q.zero) q)
    factors := factors.push (q, col)
    let mut nextSq := Array.mkEmpty n
    for i in [0:n] do
      let ci := col.getD i Q.zero
      let ri := sq.getD i #[]
      if ci.num == 0 then
        nextSq := nextSq.push ri
      else
        let qci := Q.mul q ci
        let mut newRow := Array.mkEmpty n
        for l in [0:n] do
          let cl := col.getD l Q.zero
          if cl.num == 0 then
            newRow := newRow.push (ri.getD l Q.zero)
          else
            newRow := newRow.push (Q.sub (ri.getD l Q.zero) (Q.mul qci cl))
        nextSq := nextSq.push newRow
    sq := nextSq
  return (sq, factors)

def sumIntRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumIntRange k f + f k

/-- Untrusted integer Cholesky factor producer for `B` scaled by `S`. -/
@[noinline] def approxCholInt (n : Nat) (S : Int) (B : Array (Array Int)) : Array (Array Int) := Id.run do
  let S2 : Int := S * S
  let mut C : Array (Array Int) := Array.replicate n (Array.replicate n 0)
  for j in [0:n] do
    let bj := B.getD j #[]
    let cj := C.getD j #[]
    let mut diag : Int := S2 * bj.getD j 0
    for k in [0:j] do
      let cjk := cj.getD k 0
      diag := diag - cjk * cjk
    let d : Int := if diag ≤ 0 then 1 else (Nat.sqrt diag.toNat : Int)
    let d := if d == 0 then 1 else d
    C := C.set! j (cj.set! j d)
    let cj := C.getD j #[]
    for i in [j+1:n] do
      let ci := C.getD i #[]
      let mut s : Int := S2 * (B.getD i #[]).getD j 0
      for k in [0:j] do
        s := s - ci.getD k 0 * cj.getD k 0
      let q := s / d
      C := C.set! i (ci.set! j q)
  return C

/-- Pure structural exact-`Int` Cholesky + Gershgorin PD verifier for `B` scaled by `S`.
Checks `B` symmetric and `E = S^2 * B - C * Cᵀ` strictly diagonally dominant. -/
@[noinline] def certifyIntPD (n : Nat) (S : Int) (B C : Array (Array Int)) : Bool :=
  let S2 : Int := S * S
  Simplex.allRangeFrom 0 n (fun i =>
    let bi := B.getD i #[]
    Simplex.allRangeFrom 0 n fun j =>
      bi.getD j 0 == (B.getD j #[]).getD i 0) &&
  Simplex.allRangeFrom 0 n fun i =>
    let bi := B.getD i #[]
    let ci := C.getD i #[]
    let eii := S2 * bi.getD i 0 - sumIntRange n (fun k => ci.getD k 0 * ci.getD k 0)
    let offSum := sumIntRange n (fun j =>
      if j == i then 0
      else
        let cj := C.getD j #[]
        let eij := S2 * bi.getD j 0 - sumIntRange n (fun k => ci.getD k 0 * cj.getD k 0)
        Int.ofNat eij.natAbs)
    decide (offSum < eii)

/-- Pure structural exact match to `BoundaryGramResponse.check` on `n × n` adjacency matrices. -/
@[noinline] def gramCheck (n : Nat) (upper lower : Array (Array Q))
    (factors : Array (Q × Array Q)) : Bool :=
  let uRowSum : Array Q := Array.ofFn fun i : Fin n =>
    let ui := upper.getD i.val #[]
    (List.range n).foldl (fun s k => Q.add s (ui.getD k Q.zero)) Q.zero
  let lRowSum : Array Q := Array.ofFn fun i : Fin n =>
    let li := lower.getD i.val #[]
    (List.range n).foldl (fun s k => Q.add s (li.getD k Q.zero)) Q.zero
  Simplex.allRangeFrom 0 n (fun i =>
    let ui := upper.getD i #[]
    let li := lower.getD i #[]
    Simplex.allRangeFrom 0 n fun j =>
      Q.eq (ui.getD j Q.zero) ((upper.getD j #[]).getD i Q.zero) &&
      Q.eq (li.getD j Q.zero) ((lower.getD j #[]).getD i Q.zero)) &&
  Simplex.allRangeFrom 0 factors.size (fun g =>
    let (w, vec) := factors.getD g (Q.zero, #[])
    let s := (List.range n).foldl (fun acc i => Q.add acc (vec.getD i Q.zero)) Q.zero
    Q.le Q.zero w && s.num == 0) &&
  Simplex.allRangeFrom 0 n (fun i =>
    let ui := upper.getD i #[]
    let li := lower.getD i #[]
    let ur := uRowSum.getD i Q.zero
    let lr := lRowSum.getD i Q.zero
    Simplex.allRangeFrom 0 n fun j =>
      let lu := Q.sub (if i == j then ur else Q.zero) (ui.getD j Q.zero)
      let ll := Q.sub (if i == j then lr else Q.zero) (li.getD j Q.zero)
      let diff := Q.sub lu ll
      let acc := factors.foldl (fun s (w, vec) =>
        let vi := vec.getD i Q.zero
        let vj := vec.getD j Q.zero
        if vi.num != 0 && vj.num != 0 then Q.add s (Q.mul (Q.mul w vi) vj) else s) Q.zero
      Q.eq diff acc)

end Matrix

/-! ### 6. Compiled exact-`Q` interval bisection runners (`AnnularPrice`, `Matrix`, `Market`, `Fine`, `AllCells`) -/

namespace Interval

def chordQ : Q := ⟨451125, 100000⟩
def piHi : Q := ⟨314159265358979323847, 100000000000000000000⟩
def earBound : Q := ⟨22352475, 100000000⟩
def halfLimitFalse : Q := ⟨28879660, 100000000⟩
def halfLimitTrue : Q := ⟨60601634, 100000000⟩
def invRootScale : Q := ⟨1, 1000000000000000000⟩
def eps5 : Q := ⟨1, 100000⟩

structure Band where
  loSq : Q
  hiSq : Q
  cu : Q
  cLo : Q
  cHi : Q
  aLo : Q
  aHi : Q

def dl (V W : Bounds) : Q :=
  Q.max Q.zero (Q.max (Q.subRaw V.lo W.hi) (Q.subRaw W.lo V.hi))

def du (V W : Bounds) : Q :=
  Q.max (Q.subRaw V.hi W.lo) (Q.subRaw W.hi V.lo)

def zl (V W T : Bounds) : Q :=
  let s := Q.max Q.zero (Trig.sinLoRaw (Q.half T.lo))
  Q.addRaw (Q.sqRaw (dl V W)) (Q.mulRaw ⟨4, 1⟩ (Q.mulRaw (Q.mulRaw V.lo W.lo) (Q.sqRaw s)))

def zu (V W T : Bounds) : Q :=
  let s := Trig.sinHiRaw (Q.half T.hi)
  Q.addRaw (Q.sqRaw (du V W)) (Q.mulRaw ⟨4, 1⟩ (Q.mulRaw (Q.mulRaw V.hi W.hi) (Q.sqRaw s)))

def basePrice (slope : Q) (V W T : Bounds) : Q :=
  let plHalf := Q.half (Q.mulRaw V.lo W.lo)
  let c := Q.subRaw plHalf slope
  let sHi := Trig.sinLoRaw T.hi
  Q.addRaw (Bounds.scaleLoRaw T c) (Q.mulRaw plHalf (Q.subRaw sHi T.hi))

def proposeBand (L H : Q) : Band :=
  let l := Q.max Q.zero L
  let h := Q.min ⟨4, 1⟩ H
  let lo := Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw h))
  let hi := Q.add (Trig.lowerRoot (Q.subRaw Q.one (Q.div4Raw l))) invRootScale
  let cu := Q.add (Trig.lowerRoot h) invRootScale
  let aLo := Q.max Q.zero (Q.sub (Trig.approxAngle hi) eps5)
  let aHi := Q.add (Trig.approxAngle lo) eps5
  ⟨l, h, cu, lo, hi, aLo, aHi⟩

def validBand (v : Band) : Bool :=
  if !(Q.le Q.zero v.cu && Q.le v.hiSq (Q.sqRaw v.cu) &&
       Q.le Q.zero v.cLo && Q.le v.cLo Q.one && Q.le Q.zero v.cHi &&
       Q.le (Q.sqRaw v.cLo) (Q.subRaw Q.one (Q.div4Raw v.hiSq)) &&
       Q.le (Q.subRaw Q.one (Q.div4Raw v.loSq)) (Q.sqRaw v.cHi) &&
       Q.le Q.zero v.aLo && Q.le v.aLo ⟨3, 1⟩ &&
       Q.le Q.zero v.aHi && Q.le v.aHi ⟨3, 1⟩) then false
  else
    let okLo := v.aLo.num == 0 || Trig.cosLoGe v.aLo v.cHi
    if !okLo then false
    else Trig.cosHiLe v.aHi v.cLo

def costBand (rate : Q) (v : Band) : Q :=
  let acute := Q.addRaw (Q.half (Q.mulRaw v.cu (Q.addRaw Q.one v.cHi))) (Q.mulRaw rate v.aHi)
  let obtuse := Q.addRaw (Q.half (Q.mulRaw v.cu (Q.subRaw Q.one v.cLo))) (Q.mulRaw rate (Q.subRaw piHi v.aLo))
  Q.max acute obtuse

def turnStop (extra : Q) (V W T : Bounds) : Bool :=
  if !Q.lt extra T.lo then false
  else
    let (ca, ua) := Trig.angleRow V chordQ
    if !Q.lt (Q.addRaw ua extra) T.lo then false
    else
      let (cb, ub) := Trig.angleRow W chordQ
      if !Q.lt (Q.addRaw (Q.addRaw ua ub) extra) T.lo then false
      else Trig.angleRowCheck ca ua V chordQ && Trig.angleRowCheck cb ub W chordQ

/-- Precomputed `(V, W)` invariants reused across all `T`-bisection subtrees. -/
structure VWCached where
  dlSq : Q
  duSq : Q
  vwLo4 : Q
  vwHi4 : Q
  vwLoHalf : Q
  cSlope : Q
  angState : Nat
  ca : Q
  ua : Q
  cb : Q
  ub : Q
  angSum : Q

def mkVWCached (slope : Q) (V W : Bounds) : VWCached :=
  let vwLo := Q.mulRaw V.lo W.lo
  let vwHi := Q.mulRaw V.hi W.hi
  let vwLoHalf := Q.half vwLo
  { dlSq := Q.sqRaw (dl V W)
    duSq := Q.sqRaw (du V W)
    vwLo4 := Q.mulRaw ⟨4, 1⟩ vwLo
    vwHi4 := Q.mulRaw ⟨4, 1⟩ vwHi
    vwLoHalf := vwLoHalf
    cSlope := Q.subRaw vwLoHalf slope
    angState := 0
    ca := Q.zero
    ua := Q.zero
    cb := Q.zero
    ub := Q.zero
    angSum := Q.zero }

@[inline] def zlCached (C : VWCached) (T : Bounds) : Q :=
  let s := Q.max Q.zero (Trig.sinLoRaw (Q.half T.lo))
  Q.addRaw C.dlSq (Q.mulRaw C.vwLo4 (Q.sqRaw s))

@[inline] def zuCached (C : VWCached) (T : Bounds) : Q :=
  let s := Trig.sinHiRaw (Q.half T.hi)
  Q.addRaw C.duSq (Q.mulRaw C.vwHi4 (Q.sqRaw s))

@[inline] def basePriceCached (C : VWCached) (T : Bounds) : Q :=
  let sHi := Trig.sinLoRaw T.hi
  Q.addRaw (Bounds.scaleLoRaw T C.cSlope) (Q.mulRaw C.vwLoHalf (Q.subRaw sHi T.hi))

def turnStopCached (extra : Q) (V W T : Bounds) (C : VWCached) : Bool × VWCached :=
  if !Q.lt extra T.lo then (false, C)
  else if C.angState == 3 then (false, C)
  else if C.angState == 2 then (Q.lt (Q.addRaw C.angSum extra) T.lo, C)
  else if C.angState == 1 then
    if !Q.lt (Q.addRaw C.angSum extra) T.lo then (false, C)
    else if Trig.angleRowCheck C.ca C.ua V chordQ && Trig.angleRowCheck C.cb C.ub W chordQ then
      (true, { C with angState := 2 })
    else (false, { C with angState := 3 })
  else
    let (ca, ua) := Trig.angleRow V chordQ
    let (cb, ub) := Trig.angleRow W chordQ
    let s := Q.addRaw ua ub
    let C1 := { C with angState := 1, ca := ca, ua := ua, cb := cb, ub := ub, angSum := s }
    if !Q.lt (Q.addRaw s extra) T.lo then (false, C1)
    else if Trig.angleRowCheck ca ua V chordQ && Trig.angleRowCheck cb ub W chordQ then
      (true, { C1 with angState := 2 })
    else (false, { C1 with angState := 3 })

/-- Exact compiled mirror of `SixteenSingleEar.Matrix.leaf`. -/
def matrixLeaf (extra rate slope intercept : Q) (V W T : Bounds) : Bool :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one && Q.le Q.zero rate) then
    false
  else if turnStop extra V W T then true
  else
    let low := zl V W T
    if Q.lt ⟨4, 1⟩ low then true
    else
      let b := proposeBand low (zu V W T)
      Q.le (Q.addRaw (costBand rate b) intercept) (basePrice slope V W T) && validBand b

def matrixLeafCached (extra rate intercept : Q) (V W T : Bounds) (C : VWCached) : Bool × VWCached :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one && Q.le Q.zero rate) then
    (false, C)
  else
    let (ts, C1) := turnStopCached extra V W T C
    if ts then (true, C1)
    else
      let low := zlCached C1 T
      if Q.lt ⟨4, 1⟩ low then (true, C1)
      else
        let b := proposeBand low (zuCached C1 T)
        (Q.le (Q.addRaw (costBand rate b) intercept) (basePriceCached C1 T) && validBand b, C1)

def matrixRunAux (extra rate slope intercept : Q) (V W T : Bounds) (C : VWCached) : Nat → Bool
  | 0 => (matrixLeafCached extra rate intercept V W T C).1
  | k + 1 =>
    let (ok, C1) := matrixLeafCached extra rate intercept V W T C
    if ok then true
    else
      let dV := V.width
      let dW := W.width
      let dT := T.width
      if Q.le (Q.max dV dW) (Q.mulRaw ⟨3, 1⟩ dT) then
        matrixRunAux extra rate slope intercept V W T.leftHalf C1 k &&
        matrixRunAux extra rate slope intercept V W T.rightHalf C1 k
      else if Q.le dW dV then
        let vl := V.leftHalf
        let vr := V.rightHalf
        matrixRunAux extra rate slope intercept vl W T (mkVWCached slope vl W) k &&
        matrixRunAux extra rate slope intercept vr W T (mkVWCached slope vr W) k
      else
        let wl := W.leftHalf
        let wr := W.rightHalf
        matrixRunAux extra rate slope intercept V wl T (mkVWCached slope V wl) k &&
        matrixRunAux extra rate slope intercept V wr T (mkVWCached slope V wr) k

/-- Exact compiled mirror of `SixteenSingleEar.Matrix.run`. -/
@[noinline] def matrixRun (extra rate slope intercept : Q) (V W T : Bounds) (k : Nat) : Bool :=
  matrixRunAux extra rate slope intercept V W T (mkVWCached slope V W) k

def bridgePriceCeiling (rate : Q) (b : Band) (dlVal : Q) : Q :=
  let piHiShort : Q := ⟨3927, 1250⟩
  let back :=
    if Q.lt ⟨2, 1⟩ dlVal then
      Q.subRaw (Q.mulRaw rate (Q.subRaw (Q.mulRaw ⟨2, 1⟩ piHiShort) (Q.mulRaw ⟨2, 1⟩ b.aLo)))
               (Q.half (Q.mulRaw (Q.mulRaw (Q.subRaw dlVal ⟨2, 1⟩) dlVal) b.cLo))
    else Q.mulRaw rate (Q.mulRaw ⟨2, 1⟩ piHiShort)
  let front := Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw b.cu b.cHi)) (Q.mulRaw rate (Q.mulRaw ⟨2, 1⟩ b.aHi))
  Q.max front (Q.max (Q.mulRaw rate piHiShort) back)

def bridgePriceCheck (rate dlVal fee : Q) (b : Band) : Bool :=
  if !(Q.le Q.zero rate && Q.le Q.zero dlVal &&
       Q.le (Q.sqRaw dlVal) (Q.mulRaw ⟨4, 1⟩ b.loSq) &&
       Q.le (bridgePriceCeiling rate b dlVal) fee) then false
  else validBand b

/-- Exact compiled mirror of `SeventeenBridgeCorner.Dynamics.Cells.accept`. -/
def allCellsAccept (k : Nat) (virtual : Bool) (eta slope floor : Q)
    (V W T : Bounds) : Bool :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) then false
  else
    let L := zl V W T
    let maxChordSq : Q := if virtual then ⟨16, 1⟩ else ⟨4, 1⟩
    let hl := if virtual then halfLimitTrue else halfLimitFalse
    if Q.lt maxChordSq L || Q.lt (Q.mulRaw ⟨2, 1⟩ hl) T.lo then true
    else
      let extra := Q.mulRaw (Q.mulRaw ⟨2, 1⟩ (Q.subRaw (Q.ofNat k) Q.one)) earBound
      if turnStop extra V W T then true
      else
        let H := zu V W T
        if virtual then
          let b := proposeBand (Q.div4Raw L) (Q.div4Raw H)
          let dlVal := Trig.lowerRoot (Q.max Q.zero L)
          let fee := Q.subRaw (basePrice slope V W T) floor
          bridgePriceCheck eta dlVal fee b
        else
          let b := proposeBand L H
          Q.le (Q.addRaw (costBand eta b) floor) (basePrice slope V W T) && validBand b

def allCellsAcceptCached (k : Nat) (virtual : Bool) (eta floor : Q)
    (V W T : Bounds) (C : VWCached) : Bool × VWCached :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) then (false, C)
  else
    let L := zlCached C T
    let maxChordSq : Q := if virtual then ⟨16, 1⟩ else ⟨4, 1⟩
    let hl := if virtual then halfLimitTrue else halfLimitFalse
    if Q.lt maxChordSq L || Q.lt (Q.mulRaw ⟨2, 1⟩ hl) T.lo then (true, C)
    else
      let extra := Q.mulRaw (Q.mulRaw ⟨2, 1⟩ (Q.subRaw (Q.ofNat k) Q.one)) earBound
      let (ts, C1) := turnStopCached extra V W T C
      if ts then (true, C1)
      else
        let H := zuCached C1 T
        if virtual then
          let b := proposeBand (Q.div4Raw L) (Q.div4Raw H)
          let dlVal := Trig.lowerRoot (Q.max Q.zero L)
          let fee := Q.subRaw (basePriceCached C1 T) floor
          (bridgePriceCheck eta dlVal fee b, C1)
        else
          let b := proposeBand L H
          (Q.le (Q.addRaw (costBand eta b) floor) (basePriceCached C1 T) && validBand b, C1)

def allCellsRunAux (k : Nat) (virtual : Bool) (eta slope floor : Q)
    (V W T : Bounds) (C : VWCached) : Nat → Bool
  | 0 => (allCellsAcceptCached k virtual eta floor V W T C).1
  | h + 1 =>
    let (ok, C1) := allCellsAcceptCached k virtual eta floor V W T C
    if ok then true
    else
      let dV := V.width
      let dW := W.width
      let dT := T.width
      if Q.le (Q.max dV dW) (Q.mulRaw ⟨2, 1⟩ dT) then
        allCellsRunAux k virtual eta slope floor V W T.leftHalf C1 h &&
        allCellsRunAux k virtual eta slope floor V W T.rightHalf C1 h
      else if Q.le dW dV then
        let vl := V.leftHalf
        let vr := V.rightHalf
        allCellsRunAux k virtual eta slope floor vl W T (mkVWCached slope vl W) h &&
        allCellsRunAux k virtual eta slope floor vr W T (mkVWCached slope vr W) h
      else
        let wl := W.leftHalf
        let wr := W.rightHalf
        allCellsRunAux k virtual eta slope floor V wl T (mkVWCached slope V wl) h &&
        allCellsRunAux k virtual eta slope floor V wr T (mkVWCached slope V wr) h

/-- Exact compiled mirror of `SeventeenBridgeCorner.Dynamics.Cells.run`. -/
@[noinline] def allCellsRun (k : Nat) (virtual : Bool) (eta slope floor : Q)
    (V W T : Bounds) (h : Nat) : Bool :=
  allCellsRunAux k virtual eta slope floor V W T (mkVWCached slope V W) h

/-- Exact compiled mirror of `SixteenLeaf.Surgery.Market.test`. -/
def marketTestCached (g : Bool) (extQ rateQ feeQ : Q)
    (V W T : Bounds) (C : VWCached) : Bool × VWCached :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) then (false, C)
  else
    let (ts, C1) := turnStopCached extQ V W T C
    if ts then (true, C1)
    else
      let L := zlCached C1 T
      if Q.lt ⟨16, 1⟩ L then (true, C1)
      else
        let H := zuCached C1 T
        if g && Q.le H ⟨9, 1⟩ then (true, C1)
        else
          let lowSq := Q.max (if g then ⟨9, 1⟩ else Q.zero) L
          let b := proposeBand (Q.div4Raw lowSq) (Q.div4Raw H)
          let top := Q.subRaw (basePriceCached C1 T) feeQ
          if !g && Q.le H ⟨25, 4⟩ then
            let fc := Q.max (Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw b.cu b.cHi)) (Q.mulRaw rateQ (Q.mulRaw ⟨2, 1⟩ b.aHi)))
                            (Q.mulRaw rateQ ⟨3927, 1250⟩)
            (Q.le fc top && validBand b, C1)
          else
            let dlVal := Trig.lowerRoot (Q.max Q.zero lowSq)
            (bridgePriceCheck rateQ dlVal top b, C1)

def marketRunAux (g : Bool) (extQ rateQ slopeQ feeQ : Q)
    (V W T : Bounds) (C : VWCached) : Nat → Bool
  | 0 => (marketTestCached g extQ rateQ feeQ V W T C).1
  | k + 1 =>
    let (ok, C1) := marketTestCached g extQ rateQ feeQ V W T C
    if ok then true
    else
      let dV := V.width
      let dW := W.width
      let dT := T.width
      if Q.le (Q.max dV dW) (Q.mulRaw ⟨3, 1⟩ dT) then
        marketRunAux g extQ rateQ slopeQ feeQ V W T.leftHalf C1 k &&
        marketRunAux g extQ rateQ slopeQ feeQ V W T.rightHalf C1 k
      else if Q.le dW dV then
        let vl := V.leftHalf
        let vr := V.rightHalf
        marketRunAux g extQ rateQ slopeQ feeQ vl W T (mkVWCached slopeQ vl W) k &&
        marketRunAux g extQ rateQ slopeQ feeQ vr W T (mkVWCached slopeQ vr W) k
      else
        let wl := W.leftHalf
        let wr := W.rightHalf
        marketRunAux g extQ rateQ slopeQ feeQ V wl T (mkVWCached slopeQ V wl) k &&
        marketRunAux g extQ rateQ slopeQ feeQ V wr T (mkVWCached slopeQ V wr) k

/-- Exact compiled mirror of `SixteenLeaf.Surgery.Market.run`. -/
@[noinline] def marketRun (g : Bool) (extQ rateQ slopeQ feeQ : Q)
    (V W T : Bounds) (k : Nat) : Bool :=
  marketRunAux g extQ rateQ slopeQ feeQ V W T (mkVWCached slopeQ V W) k

end Interval

/-! ### 7. Compiled bitmask graph/complex checkers (`Pair12`, `K10Dfs`) -/

namespace Bitset

def popBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => popBits k m + if (m &&& (1 <<< k)) != 0 then 1 else 0

def pop12 (m : Nat) : Nat := popBits 12 m

def touches12 (mask : Nat) : Nat :=
  let rot := ((mask >>> 1) &&& 0x7ff) ||| ((mask &&& 1) <<< 11)
  pop12 (mask &&& rot)

def starOK12 (adjMask : Array Nat) (mask : Nat) : Bool :=
  let sz := pop12 mask
  decide (5 ≤ sz) &&
  (if sz == 5 then decide (touches12 mask ≤ 2) else true) &&
  Simplex.allRangeFrom 0 12 fun i =>
    if (mask &&& (1 <<< i)) != 0 then pop12 (mask &&& adjMask.getD i 0) == 2 else true

def collectCands12 (adjMask : Array Nat) : Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if starOK12 adjMask k then acc.push (k, pop12 k) else acc
    collectCands12 adjMask k acc'

def quota12 (i j : Nat) : Nat :=
  if (i + 1) % 12 == j || (j + 1) % 12 == i then 1 else 2

def shapeOK12 (adjMask : Array Nat) : Bool :=
  Simplex.allRangeFrom 0 12 fun i =>
    let ai := adjMask.getD i 0
    Simplex.allRangeFrom 0 12 fun j =>
      if (ai &&& (1 <<< j)) != 0 then
        decide (pop12 (ai &&& adjMask.getD j 0) ≤ quota12 i j)
      else true

def twoOK12 (adjMask : Array Nat) (kCard uMask uCard vMask vCard : Nat) : Bool :=
  decide (kCard + uCard + vCard ≤ 15) &&
  Simplex.allRangeFrom 0 12 fun i =>
    let ai := adjMask.getD i 0
    Simplex.allRangeFrom 0 12 fun j =>
      if (ai &&& (1 <<< j)) != 0 then
        let c := pop12 (ai &&& adjMask.getD j 0)
        let ou := if (uMask &&& (1 <<< i)) != 0 && (uMask &&& (1 <<< j)) != 0 then 1 else 0
        let ov := if (vMask &&& (1 <<< i)) != 0 && (vMask &&& (1 <<< j)) != 0 then 1 else 0
        c + ou + ov == quota12 i j
      else true

/-- Pure structural 12-bit mask implementation of `Fifteen.TwelvePair.row`. -/
@[noinline] def pair12Row (adjMask : Array Nat) (kCard : Nat) : Bool :=
  if !shapeOK12 adjMask then true
  else
    let cands := collectCands12 adjMask 4096 #[]
    let nc := cands.size
    Simplex.allRangeFrom 0 nc fun a =>
      let (uMask, uCard) := cands.getD a (0, 0)
      Simplex.allRangeFrom 0 nc fun b =>
        let (vMask, vCard) := cands.getD b (0, 0)
        !twoOK12 adjMask kCard uMask uCard vMask vCard

/-- Pure `Init` 64-bit bitset helpers for `K10` / `K11` DFS. -/
def pop64 (w : UInt64) : Nat :=
  let x : UInt64 := w - ((w >>> 1) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  ((x * (0x0101010101010101 : UInt64)) >>> 56).toNat

def ctz64 (w : UInt64) : Nat :=
  if w == 0 then 64 else pop64 ((w &&& (0 - w)) - 1)

def allBits64Aux : Nat → UInt64 → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, w, P =>
    if w == 0 then true
    else
      let bit := ctz64 w
      P bit && allBits64Aux k (w &&& (w - 1)) P

def allBits64 (w : UInt64) (P : Nat → Bool) : Bool :=
  allBits64Aux 64 w P

def foldBits64Aux {α : Type} : Nat → UInt64 → (α → Nat → α) → α → α
  | 0, _, _, acc => acc
  | k + 1, w, f, acc =>
    if w == 0 then acc
    else
      let bit := ctz64 w
      foldBits64Aux k (w &&& (w - 1)) f (f acc bit)

def foldBits64 {α : Type} (w : UInt64) (f : α → Nat → α) (acc : α) : α :=
  foldBits64Aux 64 w f acc

structure K10Face where
  idx : Nat
  word : Nat
  bit : UInt64
  notBit : UInt64
  edges : UInt64
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e0b : UInt64
  e1b : UInt64
  e2b : UInt64
  d10 : Nat
  d11 : Nat
  d12 : Nat
  deriving Inhabited

structure K10Tables where
  pool : Array K10Face
  adj : Array (Array K10Face)
  adjM0 : Array UInt64
  adjM1 : Array UInt64
  adjM2 : Array UInt64
  notAdjM0 : Array UInt64
  notAdjM1 : Array UInt64
  notAdjM2 : Array UInt64
  bnd64 : UInt64
  poseRanks : Array (Array Nat)
  posePows : Array (Array Nat)
  codes : Array Nat

def k10IsBit3 (w0 w1 w2 : UInt64) (p : K10Face) : Bool :=
  let w := if p.word == 0 then w0 else if p.word == 1 then w1 else w2
  (w &&& p.bit) != 0

def k10SetBit3 (w0 w1 w2 : UInt64) (p : K10Face) : UInt64 × UInt64 × UInt64 :=
  if p.word == 0 then (w0 ||| p.bit, w1, w2)
  else if p.word == 1 then (w0, w1 ||| p.bit, w2)
  else (w0, w1, w2 ||| p.bit)

def k10ClrBit3 (w0 w1 w2 : UInt64) (p : K10Face) : UInt64 × UInt64 × UInt64 :=
  if p.word == 0 then (w0 &&& p.notBit, w1, w2)
  else if p.word == 1 then (w0, w1 &&& p.notBit, w2)
  else (w0, w1, w2 &&& p.notBit)

def k10MaskEdgeAvail (T : K10Tables) (e : Nat) (a0 a1 a2 : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  (a0 &&& T.notAdjM0.getD e 0, a1 &&& T.notAdjM1.getD e 0, a2 &&& T.notAdjM2.getD e 0)

def k10MarkForced (T : K10Tables) (e : Nat) (nu0 nu1 nu2 nvis f0 f1 f2 : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  (T.adj.getD e #[]).foldl (fun (x0, x1, x2) q =>
    if (q.edges &&& nvis) == q.edges && !k10IsBit3 nu0 nu1 nu2 q then
      k10SetBit3 x0 x1 x2 q
    else (x0, x1, x2)) (f0, f1, f2)

def k10EdgeDegreeNat (T : K10Tables) (a0 a1 a2 : UInt64) (e : Nat) : Nat :=
  if e < 63 then
    pop64 (a0 &&& T.adjM0.getD e 0) +
    pop64 (a1 &&& T.adjM1.getD e 0) +
    pop64 (a2 &&& T.adjM2.getD e 0)
  else 1000

def k10BestDebt (T : K10Tables) (dm a0 a1 a2 : UInt64) : Nat × Nat :=
  foldBits64 dm (fun (bestLen, bestEdge) e =>
    let cnt := k10EdgeDegreeNat T a0 a1 a2 e
    if cnt < bestLen then (cnt, e) else (bestLen, bestEdge)) (1000, 63)

def k10FindCode (codes : Array Nat) (key lo hi : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if hi ≤ lo then none
    else
      let mid := (lo + hi) / 2
      let v := codes.getD mid 0
      if v == key then some mid
      else if v < key then k10FindCode codes key (mid + 1) hi k
      else k10FindCode codes key lo mid k

def k10LeafBestAux (T : K10Tables) (idxs : List Nat) (p : Nat) (acc : Nat × Nat) : Nat → Nat × Nat
  | 0 => acc
  | k + 1 =>
    let (bestMin, bestKey) := acc
    let rArr := T.poseRanks.getD p #[]
    let mn := idxs.foldl (fun m i => min m (rArr.getD i 286)) 286
    let next :=
      if mn ≤ bestMin then
        let pArr := T.posePows.getD p #[]
        let key := idxs.foldl (fun s i => s + pArr.getD i 0) 0
        if bestKey < key then (mn, key) else (bestMin, bestKey)
      else (bestMin, bestKey)
    k10LeafBestAux T idxs (p + 1) next k

@[noinline] def k10LeafCheck (T : K10Tables) (idxs : List Nat) : Bool :=
  match k10FindCode T.codes (k10LeafBestAux T idxs 0 (286, 0) 120).2 0 3213 13 with
  | none => false
  | some z => decide (z < 3213)

def k10StepState (T : K10Tables) (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64) (p : K10Face) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Nat :=
  let (nu0, nu1, nu2) := k10SetBit3 u0 u1 u2 p
  let (a0', a1', a2') := k10ClrBit3 a0 a1 a2 p
  let (f0', f1', f2') := k10ClrBit3 f0 f1 f2 p
  let nvis := vis ||| p.edges
  let newFil := p.edges &&& (vis ||| T.bnd64)
  let nfil := fil ||| newFil
  let (a0', a1', a2') := if (newFil &&& p.e0b) != 0 then k10MaskEdgeAvail T p.e0 a0' a1' a2' else (a0', a1', a2')
  let (a0', a1', a2') := if (newFil &&& p.e1b) != 0 then k10MaskEdgeAvail T p.e1 a0' a1' a2' else (a0', a1', a2')
  let (a0', a1', a2') := if (newFil &&& p.e2b) != 0 then k10MaskEdgeAvail T p.e2 a0' a1' a2' else (a0', a1', a2')
  let add0 := (vis &&& p.e0b) == 0
  let add1 := (vis &&& p.e1b) == 0
  let add2 := (vis &&& p.e2b) == 0
  let (f0', f1', f2') := if add0 then k10MarkForced T p.e0 nu0 nu1 nu2 nvis f0' f1' f2' else (f0', f1', f2')
  let (f0', f1', f2') := if add1 then k10MarkForced T p.e1 nu0 nu1 nu2 nvis f0' f1' f2' else (f0', f1', f2')
  let (f0', f1', f2') := if add2 then k10MarkForced T p.e2 nu0 nu1 nu2 nvis f0' f1' f2' else (f0', f1', f2')
  let addE := (if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0)
  (nu0, nu1, nu2, a0', a1', a2', f0', f1', f2', nvis, nfil, addE)

@[noinline] def k10Dfs (T : K10Tables) (idxs : List Nat)
    (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil : UInt64)
    (sCard skelCard d10 d11 d12 : Nat) : Nat → Bool
  | 0 =>
    if skelCard != 26 || (T.bnd64 &&& vis) != T.bnd64 || (vis &&& fil) != vis ||
       (f0 ||| f1 ||| f2) != 0 ||
       d10 < 4 || d10 > 9 || d11 < 4 || d11 > 9 || d12 < 4 || d12 > 9 then true
    else k10LeafCheck T idxs
  | k + 1 =>
    if skelCard > 26 then true
    else if (f0 ||| f1 ||| f2) != 0 then
      if sCard + pop64 f0 + pop64 f1 + pop64 f2 > 14 then true
      else
        let fi := if f0 != 0 then ctz64 f0 else if f1 != 0 then 64 + ctz64 f1 else 128 + ctz64 f2
        if fi < 151 then
          let p := T.pool.getD fi default
          if !k10IsBit3 a0 a1 a2 p then true
          else
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis, nfil, addE) :=
              k10StepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p
            k10Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis nfil
              (sCard + 1) (skelCard + addE) (d10 + p.d10) (d11 + p.d11) (d12 + p.d12) k
        else true
    else
      let dm := (T.bnd64 ||| vis) &&& (~~~ fil)
      let (bestLen, bestEdge) := k10BestDebt T dm a0 a1 a2
      if bestLen == 0 then true
      else
        let (c0, c1, c2) :=
          if bestEdge < 63 then
            (a0 &&& T.adjM0.getD bestEdge 0, a1 &&& T.adjM1.getD bestEdge 0, a2 &&& T.adjM2.getD bestEdge 0)
          else (a0, a1, a2)
        allBits64 c0 (fun i =>
          if i < 151 then
            let p := T.pool.getD i default
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis, nfil, addE) :=
              k10StepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p
            k10Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis nfil
              (sCard + 1) (skelCard + addE) (d10 + p.d10) (d11 + p.d11) (d12 + p.d12) k
          else true) &&
        allBits64 c1 (fun i =>
          if 64 + i < 151 then
            let p := T.pool.getD (64 + i) default
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis, nfil, addE) :=
              k10StepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p
            k10Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis nfil
              (sCard + 1) (skelCard + addE) (d10 + p.d10) (d11 + p.d11) (d12 + p.d12) k
          else true) &&
        allBits64 c2 (fun i =>
          if 128 + i < 151 then
            let p := T.pool.getD (128 + i) default
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis, nfil, addE) :=
              k10StepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis fil p
            k10Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis nfil
              (sCard + 1) (skelCard + addE) (d10 + p.d10) (d11 + p.d11) (d12 + p.d12) k
          else true)

end Bitset

/-! ### 8. Compiled `EarScreen` 17-node difference-closure filter -/

namespace Ear

def den : Int := 1000000000
def top : Int := 2000000000

def boundInt : Nat → Int
  | 0 => 71150021
  | 1 => 146300000
  | 2 => 231569790
  | _ => 346987971

def addTri26 (adj : Array Nat) (a b c : Nat) : Array Nat :=
  let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  let adj := adj.set! a (adj.getD a 0 ||| m)
  let adj := adj.set! b (adj.getD b 0 ||| m)
  adj.set! c (adj.getD c 0 ||| m)

def cursorArrAux (w : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let i := acc.size - 1
    let s' := s + (w.getD i 0 - 1)
    cursorArrAux w n s' (acc.push s')

def cursorArr (w : Array Nat) : Array Nat :=
  cursorArrAux w 17 0 #[0]

def addInnerLoop (ci i : Nat) : Nat → Array Nat → Array Nat
  | 0, adj => adj
  | h + 1, adj =>
    let adj := addInnerLoop ci i h adj
    let k := (ci + h) % 9
    addTri26 adj (17 + (k + 1) % 9) (17 + k) i

def buildAdjLoop (w cur : Array Nat) : Nat → Array Nat → Array Nat
  | 0, adj => adj
  | i + 1, adj =>
    let adj := buildAdjLoop w cur i adj
    let wi := w.getD i 0
    if wi == 0 then
      addTri26 adj ((i + 16) % 17) i ((i + 1) % 17)
    else
      let v := 17 + (cur.getD (i + 1) 0 % 9)
      let nxt := (i + 1) % 17
      let fin := if w.getD nxt 0 == 0 then (i + 2) % 17 else nxt
      let adj := addTri26 adj v i fin
      addInnerLoop (cur.getD i 0) i (wi - 1) adj

def buildAdj (w : Array Nat) : Array Nat :=
  buildAdjLoop w (cursorArr w) 17 (Array.replicate 26 0)

def pathLinks (adj : Array Nat) (g : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    pathLinks adj g k &&
      (adj.getD ((g / (26 ^ k)) % 26) 0).testBit ((g / (26 ^ (k + 1))) % 26)

def lawfulFast (adj : Array Nat) (i j c : Nat) : Bool :=
  if c == 0 then j == (i + 1) % 17
  else if c == 1 then i == (j + 1) % 17
  else
    let g := c - 2
    let h := (g / 456976) % 4
    let st : Int := (((j + 17 - i) % 17 : Nat) : Int)
    let p0 := g % 26
    let ph := (g / (26 ^ h)) % 26
    (p0 == i || p0 == (i + 1) % 17) &&
    (ph == j || ph == (j + 1) % 17) &&
    pathLinks adj g h &&
    decide (st * 71150021 < den - boundInt h)

def wallInt (i j : Nat) : Int := if j < i then den else 0

def costInt (i j c : Nat) : Int :=
  if c == 0 then 71150021 - wallInt i j
  else if c == 1 then wallInt j i
  else boundInt (((c - 2) / 456976) % 4) - wallInt i j

def cheapestStep (adj : Array Nat) (i j : Nat) (best : Int) (c : Nat) : Int :=
  if lawfulFast adj i j c then
    let v := costInt i j c
    if v < best then v else best
  else best

def extendLayer (nbrs : Array (List Nat)) (pow : Nat) (p : Array (Option Nat)) : Array (Option Nat) :=
  Array.ofFn fun y : Fin 26 =>
    match (nbrs.getD y.val []).findSome? (fun x => p.getD x none) with
    | none => none
    | some raw => some (raw + y.val * pow)

def buildMatrix (adj : Array Nat) : Array (Array Int) :=
  let nbrs : Array (List Nat) := Array.ofFn fun y : Fin 26 =>
    let mask := adj.getD y.val 0
    (List.range 26).filter fun x => mask.testBit x
  Array.ofFn fun i : Fin 17 =>
    let i1 := (i.val + 1) % 17
    let p0 : Array (Option Nat) := Array.ofFn fun x : Fin 26 =>
      if x.val == i.val || x.val == i1 then some x.val else none
    let p1 := extendLayer nbrs 26 p0
    let p2 := extendLayer nbrs 676 p1
    let p3 := extendLayer nbrs 17576 p2
    Array.ofFn fun j : Fin 17 =>
      let j1 := (j.val + 1) % 17
      let best := if i.val == j.val then 0 else top
      let best := cheapestStep adj i.val j.val best 0
      let best := cheapestStep adj i.val j.val best 1
      let stepLayer (best : Int) (h : Nat) (p : Array (Option Nat)) : Int :=
        match (p.getD j.val none).or (p.getD j1 none) with
        | none => best
        | some raw => cheapestStep adj i.val j.val best (2 + h * 456976 + raw)
      let best := stepLayer best 0 p0
      let best := stepLayer best 1 p1
      let best := stepLayer best 2 p2
      stepLayer best 3 p3

def relaxStep (M : Array (Array Int)) (k : Nat) : Array (Array Int) :=
  let rk := M.getD k #[]
  Array.ofFn fun i : Fin 17 =>
    let ri := M.getD i.val #[]
    let mik := ri.getD k top
    Array.ofFn fun j : Fin 17 =>
      let mij := ri.getD j.val top
      let sum := mik + rk.getD j.val top
      if sum < mij then sum else mij

def checkCloseAux (M : Array (Array Int)) (k : Nat) : Bool :=
  if k < 17 then
    if (M.getD k #[]).getD k top < 0 then false
    else checkCloseAux (relaxStep M k) (k + 1)
  else
    Simplex.allRangeFrom 0 17 fun i => decide (0 ≤ (M.getD i #[]).getD i top)
termination_by 17 - k

/-- Compiled exact mirror of `EarRing.Screen.check` taking `w : Array Nat` of length 17. -/
@[noinline] def screenCheck (w : Array Nat) : Bool :=
  checkCloseAux (buildMatrix (buildAdj w)) 0

end Ear

/-! ### 9. Compiled sparse upper-triangular `HermitianSchur` kernel -/

namespace HermitianSchur

/-- Collect strictly increasing active indices `j ∈ [pos, n)` with `rowAk[j] ≠ 0 ∨ rowBk[j] ≠ 0`. -/
def collectActive (rowAk rowBk : Array Int) (n : Nat) (pos : Nat) (acc : Array Nat) : Array Nat :=
  if pos < n then
    let acc' :=
      if rowAk.getD pos 0 != 0 || rowBk.getD pos 0 != 0 then acc.push pos else acc
    collectActive rowAk rowBk n (pos + 1) acc'
  else acc
termination_by n - pos

/-- Update row `i` (`rowAi, rowBi`) at columns `active[v]` for `v ∈ [vStart, active.size)`. -/
def updateRowOffDiag (rowAk rowBk : Array Int) (active : Array Nat)
    (aki bki p : Int) (v : Nat) (rowAi rowBi : Array Int) : Array Int × Array Int :=
  if hv : v < active.size then
    let j := active[v]
    let akj := rowAk.getD j 0
    let bkj := rowBk.getD j 0
    let newA := rowAi.getD j 0 - (aki * akj + bki * bkj) / p
    let newB := rowBi.getD j 0 - (aki * bkj - bki * akj) / p
    updateRowOffDiag rowAk rowBk active aki bki p (v + 1)
      (rowAi.set! j newA) (rowBi.set! j newB)
  else (rowAi, rowBi)
termination_by active.size - v

/-- Sparse upper-triangular Schur elimination for all active rows `u ∈ [uStart, active.size)`. -/
def updateActiveRows (rowAk rowBk : Array Int) (active : Array Nat)
    (p diagPen : Int) (u : Nat) (A B : Array (Array Int)) :
    Array (Array Int) × Array (Array Int) :=
  if hu : u < active.size then
    let i := active[u]
    let aki := rowAk.getD i 0
    let bki := rowBk.getD i 0
    let rowAi := A.getD i #[]
    let rowBi := B.getD i #[]
    let A := A.set! i #[]
    let B := B.set! i #[]
    let diagNew := rowAi.getD i 0 - (aki * aki + bki * bki + p - 1) / p - diagPen
    let rowAi := rowAi.set! i diagNew
    let rowBi := rowBi.set! i 0
    let (rowAi, rowBi) := updateRowOffDiag rowAk rowBk active aki bki p (u + 1) rowAi rowBi
    updateActiveRows rowAk rowBk active p diagPen (u + 1) (A.set! i rowAi) (B.set! i rowBi)
  else (A, B)
termination_by active.size - u

/-- Compiled exact mirror of `DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur` using
    sparse upper-triangular in-place updates. -/
@[noinline] def runSchur (n k : Nat) (A B : Array (Array Int)) : Bool :=
  if k < n then
    let rowAk := A.getD k #[]
    let rowBk := B.getD k #[]
    let p := rowAk.getD k 0
    if p == 0 then
      let active := collectActive rowAk rowBk n (k + 1) #[]
      if active.size == 0 then runSchur n (k + 1) A B else false
    else if 0 < p then
      let active := collectActive rowAk rowBk n (k + 1) #[]
      let cnt := active.size
      if cnt == 0 then
        runSchur n (k + 1) A B
      else
        let diagPen : Int := 2 * Int.ofNat (cnt - 1)
        let (A', B') := updateActiveRows rowAk rowBk active p diagPen 0 A B
        runSchur n (k + 1) A' B'
    else false
  else true
termination_by n - k

/-- In-place entry addition on an `n × n` integer table. -/
@[inline] def hAddFast (t : Array (Array Int)) (a b : Nat) (v : Int) : Array (Array Int) :=
  if ha : a < t.size then
    let row := t[a]
    if hb : b < row.size then
      let t' := t.set a #[]
      let row' := row.set b (row[b] + v)
      t'.set! a row'
    else t
  else t

/-- Compiled exact mirror of `DiskCovering.Energy.Schur.Exact.HermitianSchur.buildTablesAux` taking
    flattened `(num, den, tag, a, b)` tuples (`tag`: 0=norm, 1=rod, 2=cross). -/
def buildTablesAux (M : Nat) :
    List (Int × Nat × Nat × Nat × Nat) → Array (Array Int) × Array (Array Int) →
    Array (Array Int) × Array (Array Int)
  | [], st => st
  | (num, den, tag, a, b) :: rest, (A, B) =>
    let h : Int := num * Int.ofNat (M / den)
    if tag == 0 then
      buildTablesAux M rest (hAddFast A a a (2 * h), B)
    else if tag == 1 then
      let A1 := hAddFast A a a (2 * h)
      let A2 := hAddFast A1 b b (2 * h)
      let A3 := hAddFast A2 a b (-(2 * h))
      let A4 := hAddFast A3 b a (-(2 * h))
      buildTablesAux M rest (A4, B)
    else
      let B1 := hAddFast B a b h
      let B2 := hAddFast B1 b a (-h)
      buildTablesAux M rest (A, B2)

def commonDen : List (Int × Nat × Nat × Nat × Nat) → Nat
  | [] => 1
  | (_, den, _, _, _) :: rest => Nat.lcm den (commonDen rest)

/-- Compiled exact mirror of `DiskCovering.Energy.Schur.Exact.HermitianSchur.check`. -/
@[noinline] def checkTerms (n : Nat) (ts : List (Int × Nat × Nat × Nat × Nat)) : Bool :=
  let M := commonDen ts * (2 ^ 32)
  let zero := Array.replicate n (Array.replicate n (0 : Int))
  let (A, B) := buildTablesAux M ts (zero, zero)
  runSchur n 0 A B

end HermitianSchur

/-! ### 10. Compiled `FlowBlocks` integer-row assembler and 16×16 symmetric Schur checker -/

namespace Flow

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def choicesTable : Array (Array Nat) :=
  (Array.range 22).map fun n => (Array.range 7).map (binom n ·)

@[inline] def chooseFast (choices : Array (Array Nat)) (n k : Nat) : Nat :=
  (choices.getD n #[]).getD k 0

def digitAux (choices : Array (Array Nat)) (count residual : Nat) : Nat → Nat → Nat
  | 0, best => best
  | n + 1, best =>
    let best' := digitAux choices count residual n best
    if chooseFast choices n count ≤ residual then n else best'

def digitFast (choices : Array (Array Nat)) (last count residual : Nat) : Nat :=
  digitAux choices count residual (last + 1) 0

def digitsFast (choices : Array (Array Nat)) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, last, residual =>
    let n := digitFast choices last (k + 1) residual
    digitsFast choices k (n - 1) (residual - chooseFast choices n (k + 1)) ++ [n - k]

def rankAux (choices : Array (Array Nat)) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | a :: rest, i, acc => rankAux choices rest (i + 1) (acc + chooseFast choices (a + i) (i + 1))

def rankFast (choices : Array (Array Nat)) (row : List Nat) : Nat :=
  rankAux choices row 0 0

abbrev Factor := Nat × Option Nat

def factorFast (codes : Array Nat) (j : Nat) : Factor :=
  (codes.getD j 0, if j == 0 then none else some (codes.getD (j - 1) 0))

def knotsFast (codes : Array Nat) : List Nat :=
  (List.range 17).filter fun j => j == 0 || codes.getD j 0 != codes.getD (j - 1) 0

def combinationsFast : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, a :: rest => ((combinationsFast n (a :: rest)).map (a :: ·)) ++ combinationsFast (n + 1) rest

def seedAddressesFast (choices : Array (Array Nat)) (codes : Array Nat) : List (Nat × List Factor) :=
  (combinationsFast 6 (knotsFast codes)).map fun tuple =>
    (rankFast choices tuple, tuple.map (factorFast codes))

def multiplyPoly (row : Array Int) (f : Factor) : Array Int :=
  Array.ofFn fun a : Fin 43 =>
    (if f.1 ≤ a.val then row.getD (a.val - f.1) 0 else 0) -
    match f.2 with
    | none => 0
    | some b => if b ≤ a.val then row.getD (a.val - b) 0 else 0

def onePoly : Array Int := Array.ofFn fun a : Fin 43 => if a.val == 0 then 1 else 0

def polynomialFast (key : List Factor) : Array Int := key.foldl multiplyPoly onePoly

def dotPolyFwd (p scalars : Array Int) (k : Nat) (acc : Int) : Int :=
  if k < 43 then
    let c := p.getD k 0
    let acc' := if c == 0 then acc else acc + c * scalars.getD k 0
    dotPolyFwd p scalars (k + 1) acc'
  else acc
termination_by 43 - k

def addSeedFast (scalars : Array Int) (packed : Int) (rows : Array Int)
    (entry : Nat × List Factor) : Array Int :=
  let coeff := dotPolyFwd (polynomialFast entry.2) scalars 0 0
  if coeff == 0 then rows
  else rows.modify entry.1 (· + coeff * packed)

def addModeFast (choices : Array (Array Nat)) (modes : Array (Array Nat × Array Int × Int))
    (rows : Array Int) (i : Nat) : Array Int :=
  let (codes, scalars, packed) := modes.getD (i + 1) (#[], #[], 0)
  (seedAddressesFast choices codes).foldl (addSeedFast scalars packed) rows

def seedFastLoop (choices : Array (Array Nat)) (modes : Array (Array Nat × Array Int × Int))
    (i stop : Nat) (rows : Array Int) : Array Int :=
  if i < stop then
    seedFastLoop choices modes (i + 1) stop (addModeFast choices modes rows i)
  else rows
termination_by stop - i

def seedFast (choices : Array (Array Nat)) (modes : Array (Array Nat × Array Int × Int))
    (count : Nat) : Array Int :=
  seedFastLoop choices modes 0 count (Array.replicate 74613 0)

def countVal (anchors : Array Nat) (j : Nat) : Nat :=
  anchors.foldl (fun c a => if a == j then c + 1 else c) 0

def restoreTermsFast (choices : Array (Array Nat)) (anchors : Array Nat) (j : Nat) :
    List (Nat × Nat) :=
  let count := countVal anchors j
  if count == 0 then []
  else
    let tuple := anchors.toList
    let first := tuple.idxOf j
    (List.range count).map fun k =>
      (rankFast choices (tuple.take first ++ List.replicate (k + 1) (j - 1) ++ tuple.drop (first + k + 1)),
        chooseFast choices count (k + 1))

def restoreRowFast (choices : Array (Array Nat)) (anchors : Array Nat) (rows : Array Int)
    (j s : Nat) : Int :=
  let count := countVal anchors j
  if count == 0 then rows.getD s 0
  else
    (restoreTermsFast choices anchors j).foldl (fun sum (r, w) =>
      sum + (w : Int) * rows.getD r 0) (rows.getD s 0)

def restoreStageFast (choices : Array (Array Nat)) (anchorRows : Array (Array Nat))
    (rows : Array Int) (j : Nat) : Array Int :=
  Array.ofFn fun s : Fin 74613 => restoreRowFast choices (anchorRows.getD s.val #[]) rows j s.val

def restoreStagesFast (choices : Array (Array Nat)) (anchorRows : Array (Array Nat))
    (initial : Array Int) : Nat → Array Int
  | 0 => initial
  | j + 1 =>
    let prev := restoreStagesFast choices anchorRows initial j
    if j + 1 < 17 then restoreStageFast choices anchorRows prev (j + 1) else prev

@[noinline] def assembleModes (modes : Array (Array Nat × Array Int × Int)) (count : Nat) :
    Array Int :=
  let choices := choicesTable
  let anchorRows := Array.ofFn fun s : Fin 74613 => (digitsFast choices 6 21 s.val).toArray
  restoreStagesFast choices anchorRows (seedFast choices modes count) 16

/-! Fast 16×16 symmetric unpack + Schur check for `FlowBlocks` -/

def half160 : Int := 2 ^ 159
def base160 : Int := 2 ^ 160

@[inline] def first160 (x : Int) : Int := (x + half160) % base160 - half160
@[inline] def rest160 (x : Int) : Int := (x + half160) / base160

def unpackArrayAux (z : Int) : Nat → Array Int → Array Int
  | 0, acc => acc
  | n + 1, acc => unpackArrayAux (rest160 z) n (acc.push (first160 z))

@[inline] def upperSlot16 (i j : Nat) : Nat :=
  let lo := if i ≤ j then i else j
  let hi := if i ≤ j then j else i
  (lo * 16 - lo * (lo - 1) / 2 + (hi - lo)) % 136

def shiftDiag : Int := 10 ^ 24

def zero16 : Array (Array Int) := Array.replicate 16 (Array.replicate 16 (0 : Int))

@[noinline] def checkPackedRow16 (z : Int) : Bool :=
  let row := unpackArrayAux z 136 (Array.mkEmpty 136)
  let A : Array (Array Int) := Array.ofFn fun i : Fin 16 =>
    Array.ofFn fun j : Fin 16 =>
      let v := row.getD (upperSlot16 i.val j.val) 0
      if i.val == j.val then v - shiftDiag else v
  HermitianSchur.runSchur 16 0 A zero16

def checkRangeAux (rows : Array Int) (lo : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, d =>
    if lo + d < 74613 then
      checkPackedRow16 (rows.getD (lo + d) 0) && checkRangeAux rows lo rem (d + 1)
    else false

@[noinline] def checkPackedRange (rows : Array Int) (lo stop : Nat) : Bool :=
  decide (lo ≤ stop ∧ stop ≤ 74613) && checkRangeAux rows lo (stop - lo) 0

@[noinline] def checkRowBounds (rows : Array Int) : Bool :=
  let limit : Int := 2 ^ (160 * 136)
  (rows.size == 74613) && rows.all (fun r => decide (-limit < r ∧ r < limit))

end Flow

/-! ### 11. Compiled `OrbitShortWalk` and `OrbitSchedule` bitmask kernels -/

namespace Orbit

@[inline] def bit29 (i : Nat) : Nat := (1 : Nat) <<< (i % 29)

@[inline] def pairMask (i : Nat) : Nat :=
  ((1 : Nat) <<< (i % 17)) ||| ((1 : Nat) <<< ((i % 17 + 1) % 17))

def anchorMasks : Array Nat :=
  Array.ofFn fun i : Fin 17 => pairMask i.val

def turnAtAux (cuts : Array Int) (j : Nat) (t : Nat) : Nat :=
  if t < 10 then
    let wt := cuts.getD t 0
    let m := (wt - (j : Int) + 16) / 17
    let x := (j : Int) + 17 * m
    if wt ≤ x && x < cuts.getD (t + 1) 0 then t
    else turnAtAux cuts j (t + 1)
  else 0
termination_by 10 - t

@[inline] def outerMask (single : Bool) (ear : Nat) (cuts : Array Int) (i : Nat) : Nat :=
  if i < 17 then
    if single && i == 0 then
      bit29 0 ||| bit29 1 ||| bit29 2
    else if single && i == 1 then
      bit29 (17 + ear % 10) ||| bit29 0 ||| bit29 2
    else
      bit29 i ||| bit29 ((i + 1) % 17) ||| bit29 (17 + (ear + turnAtAux cuts i 0) % 10)
  else
    let s := i - 17
    let t := (s + 10 - ear) % 10
    let c := cuts.getD (if single then (t + 1) % 10 else t + 1) 0
    bit29 (17 + s % 10) ||| bit29 (17 + (s + 1) % 10) ||| bit29 ((c % 17).toNat)

def faceRowsArr (single : Bool) (ear : Nat) (cuts : Array Int) (core : Array Nat) : Array Nat :=
  Array.ofFn fun j : Fin 39 =>
    if j.val < 27 then outerMask single ear cuts j.val
    else core.getD (j.val - 27) 0

def linesArr (single : Bool) (ear : Nat) (cuts : Array Int) (core : Array Nat) : Array Nat :=
  Array.ofFn fun j : Fin 56 =>
    if j.val < 17 then anchorMasks.getD j.val 0
    else if j.val < 44 then outerMask single ear cuts (j.val - 17)
    else core.getD (j.val - 44) 0

/-- Exact mirror of `ShortWalk.grow` over a 56-element bitmask array (right-to-left fold). -/
def growArrAux (rows : Array Nat) (front : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let r := rows.getD n 0
    let acc' := if (r &&& front) == 0 then acc else (r ||| acc)
    growArrAux rows front n acc'

@[inline] def growArr (rows : Array Nat) (front : Nat) : Nat :=
  growArrAux rows front rows.size front

@[inline] def allowedFast (caps : Array Bool) (h k : Nat) : Bool :=
  if h < 17 && k < 9 then caps.getD (9 * h + k) false else false

def stepArr (caps : Array Bool) (rows : Array Nat) (u h k : Nat) : Bool :=
  if k == 2 then h == 1
  else
    let one := growArr rows (pairMask u)
    let visited :=
      if k == 4 then one
      else if k == 6 then growArr rows one
      else if k == 8 then growArr rows (growArr rows one)
      else 0
    allowedFast caps h k && ((visited &&& pairMask (u + h)) != 0)

def walkArr (caps : Array Bool) (rows : Array Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (h, k) :: xs, u => stepArr caps rows u h k && walkArr caps rows xs (u + h)

/-- Compiled exact mirror of `SingleOrbits.ShortWalk.test` (when all `(h, k)` in plan satisfy `h < 17 ∧ k < 9`). -/
@[noinline] def shortWalkTest (coreMasks : Array (Array Nat)) (caps : Array Bool)
    (plans : Array ((List (Nat × Nat) × Bool) × (List (Nat × Nat) × Bool)))
    (shape : Nat) (single : Bool) (ear : Nat) (cuts : Array Int) (tag : Nat) : Bool :=
  match plans[tag / 34]? with
  | none => false
  | some both =>
    let s := if tag % 2 == 0 then both.1 else both.2
    if s.2 then
      let rows := linesArr single ear cuts (coreMasks.getD shape #[])
      walkArr caps rows s.1 ((tag / 2) % 17)
    else false

/-- Compiled exact mirror of `SingleOrbits.Ledger.edgeAt` over a 39-element bitmask array. -/
def edgeArrAux (rows : Array Nat) (mask : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => ((rows.getD n 0 &&& mask) == mask) || edgeArrAux rows mask n

@[inline] def edgeArr (rows : Array Nat) (a b : Nat) : Bool :=
  (a != b) && edgeArrAux rows (((1 : Nat) <<< a) ||| ((1 : Nat) <<< b)) rows.size

/-- Compiled exact mirror of `SingleOrbits.Ledger.tipAt`. -/
@[noinline] def tipAtFast (coreMasks : Array (Array Nat)) (shape : Nat) (single : Bool)
    (ear : Nat) (cuts : Array Int) (j : Nat) : Bool :=
  let rows := faceRowsArr single ear cuts (coreMasks.getD shape #[])
  let s := (ear + j) % 10
  let a := (17 + (s + 9) % 10) % 29
  let b := (17 + s % 10) % 29
  let c := (17 + (s + 1) % 10) % 29
  let d := ((cuts.getD j 0 % 17).toNat) % 29
  edgeArr rows a b && edgeArr rows a c && edgeArr rows a d &&
    edgeArr rows b c && edgeArr rows b d && edgeArr rows c d

end Orbit

/-!
### Pure-`Init` `N29Native` additions for `B15/K11/CensusBlocks` and `B16/Ear/ElevenChecks`
- `K11`: 64-bit bitset DFS + canonical atlas leaf check (`166` faces, `69` edges, `132` poses, `1296` codes).
- `TrigFast`: certified `bisectAngleFast`, 80-bit interval `cosLoGeFast`/`cosHiLeFast`, dyadic `sinCache512`, `matrixRunFast`.
-/

/-! ### Part 1: Compiled `K11` DFS for `B15/K11/CensusBlocks` -/

namespace K11

def pop8 : Array Nat := Array.ofFn fun i : Fin 256 =>
  ((List.finRange 8).filter fun b => i.val.testBit b.val).length

def ctz8 : Array Nat := Array.ofFn fun i : Fin 256 =>
  ((List.finRange 8).find? fun b => i.val.testBit b.val).map Fin.val |>.getD 8

def bits8 : Array (List Nat) := Array.ofFn fun i : Fin 256 =>
  ((List.finRange 8).filter fun b => i.val.testBit b.val).map Fin.val

@[inline] def byteAt (x : UInt64) (bi : Nat) : Nat :=
  ((x >>> (bi * 8).toUInt64) &&& 255).toNat

@[inline] def pop64 (x : UInt64) : Nat :=
  if x == 0 then 0 else
  pop8[byteAt x 0]! + pop8[byteAt x 1]! + pop8[byteAt x 2]! + pop8[byteAt x 3]! +
  pop8[byteAt x 4]! + pop8[byteAt x 5]! + pop8[byteAt x 6]! + pop8[byteAt x 7]!

def ctz64Aux (x : UInt64) : Nat → Nat
  | 0 => 64
  | n + 1 =>
    let bi := 7 - n
    let b := byteAt x bi
    if b != 0 then bi * 8 + ctz8[b]! else ctz64Aux x n

@[inline] def ctz64 (x : UInt64) : Nat := ctz64Aux x 8

def allBits64Aux (x : UInt64) (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let bi := 7 - n
    let b := byteAt x bi
    (if b == 0 then true else (bits8[b]!).all fun off => f (bi * 8 + off)) &&
      allBits64Aux x f n

@[inline] def allBits64 (x : UInt64) (f : Nat → Bool) : Bool :=
  if x == 0 then true else allBits64Aux x f 8

def foldBits64Aux {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) : Nat → α
  | 0 => acc
  | n + 1 =>
    let bi := 7 - n
    let b := byteAt x bi
    let acc' := if b == 0 then acc else (bits8[b]!).foldl (fun a off => f a (bi * 8 + off)) acc
    foldBits64Aux x f acc' n

@[inline] def foldBits64 {α : Type} (x : UInt64) (f : α → Nat → α) (acc : α) : α :=
  if x == 0 then acc else foldBits64Aux x f acc 8

structure K11Face where
  idx : Nat
  word : Nat
  bit : UInt64
  notBit : UInt64
  eMask0 : UInt64
  eMask1 : UInt64
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e0w : Nat
  e1w : Nat
  e2w : Nat
  e0b : UInt64
  e1b : UInt64
  e2b : UInt64
  d0 : Nat
  d1 : Nat
  d2 : Nat
  deriving Inhabited

structure K11Tables where
  pool : Array K11Face
  adj : Array (Array K11Face)
  adjM0 : Array UInt64
  adjM1 : Array UInt64
  adjM2 : Array UInt64
  notAdjM0 : Array UInt64
  notAdjM1 : Array UInt64
  notAdjM2 : Array UInt64
  bnd0 : UInt64
  bnd1 : UInt64
  poseRanks : Array (Array Nat)
  posePows : Array (Array Nat)
  codes : Array Nat

@[inline] def isBit3 (w0 w1 w2 : UInt64) (p : K11Face) : Bool :=
  let w := if p.word == 0 then w0 else if p.word == 1 then w1 else w2
  (w &&& p.bit) != 0

@[inline] def setBit3 (w0 w1 w2 : UInt64) (p : K11Face) : UInt64 × UInt64 × UInt64 :=
  if p.word == 0 then (w0 ||| p.bit, w1, w2)
  else if p.word == 1 then (w0, w1 ||| p.bit, w2)
  else (w0, w1, w2 ||| p.bit)

@[inline] def clrBit3 (w0 w1 w2 : UInt64) (p : K11Face) : UInt64 × UInt64 × UInt64 :=
  if p.word == 0 then (w0 &&& p.notBit, w1, w2)
  else if p.word == 1 then (w0, w1 &&& p.notBit, w2)
  else (w0, w1, w2 &&& p.notBit)

@[inline] def maskEdgeAvail (T : K11Tables) (e : Nat) (a0 a1 a2 : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  (a0 &&& T.notAdjM0.getD e 0, a1 &&& T.notAdjM1.getD e 0, a2 &&& T.notAdjM2.getD e 0)

@[inline] def isEdgeSet (v0 v1 : UInt64) (ew : Nat) (eb : UInt64) : Bool :=
  let v := if ew == 0 then v0 else v1
  (v &&& eb) != 0

def markForced (T : K11Tables) (e : Nat) (nu0 nu1 nu2 nvis0 nvis1 f0 f1 f2 : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  (T.adj.getD e #[]).foldl (fun (x0, x1, x2) q =>
    if (q.eMask0 &&& nvis0) == q.eMask0 && (q.eMask1 &&& nvis1) == q.eMask1 &&
        !isBit3 nu0 nu1 nu2 q then
      setBit3 x0 x1 x2 q
    else (x0, x1, x2)) (f0, f1, f2)

@[inline] def edgeDegreeNat (T : K11Tables) (a0 a1 a2 : UInt64) (e : Nat) : Nat :=
  if e < 69 then
    pop64 (a0 &&& T.adjM0.getD e 0) +
    pop64 (a1 &&& T.adjM1.getD e 0) +
    pop64 (a2 &&& T.adjM2.getD e 0)
  else 1000

def bestDebt (T : K11Tables) (dm0 dm1 a0 a1 a2 : UInt64) : Nat × Nat :=
  let r0 := foldBits64 dm0 (fun (bestLen, bestEdge) e =>
    let cnt := edgeDegreeNat T a0 a1 a2 e
    if cnt < bestLen then (cnt, e) else (bestLen, bestEdge)) (1000, 69)
  foldBits64 dm1 (fun (bestLen, bestEdge) e =>
    let e' := 64 + e
    let cnt := edgeDegreeNat T a0 a1 a2 e'
    if cnt < bestLen then (cnt, e') else (bestLen, bestEdge)) r0

/-- Binary search in DESCENDING `codes` array (matching `CoreCensus.findCode`). -/
def findCodeDesc (codes : Array Nat) (key lo hi : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if hi ≤ lo then none
    else
      let mid := (lo + hi) / 2
      let v := codes.getD mid 0
      if v == key then some mid
      else if v < key then findCodeDesc codes key lo mid k
      else findCodeDesc codes key (mid + 1) hi k

def leafBestAux (T : K11Tables) (idxs : List Nat) (p : Nat) (acc : Nat × Nat × Nat) :
    Nat → Nat × Nat × Nat
  | 0 => acc
  | k + 1 =>
    let (bestMin, bestKey, bestPose) := acc
    let rArr := T.poseRanks.getD p #[]
    let mn := idxs.foldl (fun m i => min m (rArr.getD i 364)) 364
    let next :=
      if mn ≤ bestMin then
        let pArr := T.posePows.getD p #[]
        let key := idxs.foldl (fun s i => s + pArr.getD i 0) 0
        if bestKey < key then (mn, key, p) else (bestMin, bestKey, bestPose)
      else (bestMin, bestKey, bestPose)
    leafBestAux T idxs (p + 1) next k

@[noinline] def leafCheck (T : K11Tables) (idxs : List Nat) : Bool :=
  match findCodeDesc T.codes (leafBestAux T idxs 0 (364, 0, 0) 132).2.1 0 1296 12 with
  | none => false
  | some z => decide (z < 1296)

@[inline] def innerBonus (u2 : UInt64) : Nat :=
  if (u2 &&& ((1 : UInt64) <<< 37)) != 0 then 0 else 1

@[inline] def withinReach (d0 d1 d2 k : Nat) : Bool :=
  decide (d0 ≤ 8 ∧ d1 ≤ 8 ∧ d2 ≤ 8 ∧ 5 ≤ d0 + k ∧ 5 ≤ d1 + k ∧ 5 ≤ d2 + k)

@[inline] def withinBudget (d0 d1 d2 missing : Nat) (u2 : UInt64) (k : Nat) : Bool :=
  decide ((5 - d0) + (5 - d1) + (5 - d2) + missing ≤ 2 * k + innerBonus u2)

def stepState (T : K11Tables) (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64) (p : K11Face) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × Nat × Nat :=
  let (nu0, nu1, nu2) := setBit3 u0 u1 u2 p
  let (a0', a1', a2') := clrBit3 a0 a1 a2 p
  let (f0', f1', f2') := clrBit3 f0 f1 f2 p
  let nvis0 := vis0 ||| p.eMask0
  let nvis1 := vis1 ||| p.eMask1
  let newFil0 := p.eMask0 &&& (vis0 ||| T.bnd0)
  let newFil1 := p.eMask1 &&& (vis1 ||| T.bnd1)
  let nfil0 := fil0 ||| newFil0
  let nfil1 := fil1 ||| newFil1
  let (a0', a1', a2') :=
    if isEdgeSet newFil0 newFil1 p.e0w p.e0b then maskEdgeAvail T p.e0 a0' a1' a2' else (a0', a1', a2')
  let (a0', a1', a2') :=
    if isEdgeSet newFil0 newFil1 p.e1w p.e1b then maskEdgeAvail T p.e1 a0' a1' a2' else (a0', a1', a2')
  let (a0', a1', a2') :=
    if isEdgeSet newFil0 newFil1 p.e2w p.e2b then maskEdgeAvail T p.e2 a0' a1' a2' else (a0', a1', a2')
  let add0 := !isEdgeSet vis0 vis1 p.e0w p.e0b
  let add1 := !isEdgeSet vis0 vis1 p.e1w p.e1b
  let add2 := !isEdgeSet vis0 vis1 p.e2w p.e2b
  let (f0', f1', f2') := if add0 then markForced T p.e0 nu0 nu1 nu2 nvis0 nvis1 f0' f1' f2' else (f0', f1', f2')
  let (f0', f1', f2') := if add1 then markForced T p.e1 nu0 nu1 nu2 nvis0 nvis1 f0' f1' f2' else (f0', f1', f2')
  let (f0', f1', f2') := if add2 then markForced T p.e2 nu0 nu1 nu2 nvis0 nvis1 f0' f1' f2' else (f0', f1', f2')
  let addE := (if add0 then 1 else 0) + (if add1 then 1 else 0) + (if add2 then 1 else 0)
  let freshRim :=
    pop64 ((p.eMask0 &&& (~~~ vis0)) &&& T.bnd0) +
    pop64 ((p.eMask1 &&& (~~~ vis1)) &&& T.bnd1)
  (nu0, nu1, nu2, a0', a1', a2', f0', f1', f2', nvis0, nvis1, nfil0, nfil1, addE, freshRim)

@[noinline] def k11Dfs (T : K11Tables) (idxs : List Nat)
    (u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 : UInt64)
    (sCard skelCard missing d0 d1 d2 : Nat) : Nat → Bool
  | 0 =>
    if sCard != 15 || skelCard != 28 ||
       !withinReach d0 d1 d2 0 ||
       ((T.bnd0 ||| vis0) &&& (~~~ fil0)) != 0 ||
       ((T.bnd1 ||| vis1) &&& (~~~ fil1)) != 0 ||
       (f0 ||| f1 ||| f2) != 0 then true
    else leafCheck T idxs
  | k + 1 =>
    if !withinReach d0 d1 d2 (k + 1) || !withinBudget d0 d1 d2 missing u2 (k + 1) || skelCard > 28 then true
    else if (f0 ||| f1 ||| f2) != 0 then
      if sCard + pop64 f0 + pop64 f1 + pop64 f2 > 15 then true
      else
        let fi := if f0 != 0 then ctz64 f0 else if f1 != 0 then 64 + ctz64 f1 else 128 + ctz64 f2
        if fi < 166 then
          let p := T.pool.getD fi default
          if !isBit3 a0 a1 a2 p then true
          else
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis0, nvis1, nfil0, nfil1, addE, freshRim) :=
              stepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
            k11Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis0 nvis1 nfil0 nfil1
              (sCard + 1) (skelCard + addE) (missing - freshRim) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) k
        else true
    else
      let dm0 := (T.bnd0 ||| vis0) &&& (~~~ fil0)
      let dm1 := (T.bnd1 ||| vis1) &&& (~~~ fil1)
      let (bestLen, bestEdge) := bestDebt T dm0 dm1 a0 a1 a2
      if bestLen == 0 then true
      else
        let (c0, c1, c2) :=
          if bestEdge < 69 then
            (a0 &&& T.adjM0.getD bestEdge 0, a1 &&& T.adjM1.getD bestEdge 0, a2 &&& T.adjM2.getD bestEdge 0)
          else (a0, a1, a2)
        allBits64 c0 (fun i =>
          if i < 166 then
            let p := T.pool.getD i default
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis0, nvis1, nfil0, nfil1, addE, freshRim) :=
              stepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
            k11Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis0 nvis1 nfil0 nfil1
              (sCard + 1) (skelCard + addE) (missing - freshRim) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) k
          else true) &&
        allBits64 c1 (fun i =>
          if 64 + i < 166 then
            let p := T.pool.getD (64 + i) default
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis0, nvis1, nfil0, nfil1, addE, freshRim) :=
              stepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
            k11Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis0 nvis1 nfil0 nfil1
              (sCard + 1) (skelCard + addE) (missing - freshRim) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) k
          else true) &&
        allBits64 c2 (fun i =>
          if 128 + i < 166 then
            let p := T.pool.getD (128 + i) default
            let (nu0, nu1, nu2, na0, na1, na2, nf0, nf1, nf2, nvis0, nvis1, nfil0, nfil1, addE, freshRim) :=
              stepState T u0 u1 u2 a0 a1 a2 f0 f1 f2 vis0 vis1 fil0 fil1 p
            k11Dfs T (p.idx :: idxs) nu0 nu1 nu2 na0 na1 na2 nf0 nf1 nf2 nvis0 nvis1 nfil0 nfil1
              (sCard + 1) (skelCard + addE) (missing - freshRim) (d0 + p.d0) (d1 + p.d1) (d2 + p.d2) k
          else true)

end K11

/-! ### Part 2: Fast proved-exact `bisectAngle`, `cosLoGe`/`cosHiLe`, `SinCache`, and `matrixRunFast` -/

namespace TrigFast

def aa24 : Int := (Trig.angleScale : Int) * (Trig.angleScale : Int)

/-- Unrolled exact match to `Trig.cosProposal`. -/
@[inline] def cosProposalFast (x : Nat) : Int :=
  let xx : Int := (x : Int) * (x : Int)
  let t0 : Int := 500000 * xx
  let t1 : Int := t0 * xx / (aa24 * 12)
  let t2 : Int := t1 * xx / (aa24 * 30)
  let t3 : Int := t2 * xx / (aa24 * 56)
  let t4 : Int := t3 * xx / (aa24 * 90)
  let t5 : Int := t4 * xx / (aa24 * 132)
  let t6 : Int := t5 * xx / (aa24 * 182)
  let t7 : Int := t6 * xx / (aa24 * 240)
  let t8 : Int := t7 * xx / (aa24 * 306)
  let t9 : Int := t8 * xx / (aa24 * 380)
  (Trig.cosScale : Int) - t0 + t1 - t2 + t3 - t4 + t5 - t6 + t7 - t8 + t9

@[inline] def cosApprox18 (x : Nat) : Int :=
  let xx : Int := ((x : Int) * (x : Int)) / 1000000
  let s18 : Int := 1000000000000000000
  let t0 : Int := xx / 2
  let t1 : Int := t0 * xx / (12 * s18)
  let t2 : Int := t1 * xx / (30 * s18)
  let t3 : Int := t2 * xx / (56 * s18)
  let t4 : Int := t3 * xx / (90 * s18)
  let t5 : Int := t4 * xx / (132 * s18)
  let t6 : Int := t5 * xx / (182 * s18)
  let t7 : Int := t6 * xx / (240 * s18)
  s18 - t0 + t1 - t2 + t3 - t4 + t5 - t6 + t7

@[inline] def sinApprox18 (x : Nat) : Int :=
  let x18 : Int := (x : Int) * 1000000
  let xx : Int := ((x : Int) * (x : Int)) / 1000000
  let s18 : Int := 1000000000000000000
  let t1 : Int := x18 * xx / (6 * s18)
  let t2 : Int := t1 * xx / (20 * s18)
  let t3 : Int := t2 * xx / (42 * s18)
  let t4 : Int := t3 * xx / (72 * s18)
  let t5 : Int := t4 * xx / (110 * s18)
  x18 - t1 + t2 - t3 + t4 - t5

def acosLut : Array Nat := Id.run do
  let mut arr : Array Nat := Array.mkEmpty 257
  for k in [0:257] do
    let cNum : Int := (k : Int) - 128
    arr := arr.push (Trig.bisectAngle cNum 128 0 (2 * Trig.angleScale) 42)
  return arr

def S27 : Int := 134217728
def S27N : Nat := 134217728

@[inline] def qTo27 (q : Q) : Int × Int :=
  if q.den == 0 then (0, 0)
  else
    let n : Int := (q.num * S27) / (q.den : Int)
    (n, n + 1)

@[inline] def qTo27Nat (q : Q) : Nat × Nat :=
  if q.den == 0 || q.num < 0 then (0, 0)
  else
    let n : Nat := (q.num.toNat * S27N) / q.den
    (n, n + 1)

@[inline] def sqrt27Nat (xLo xHi : Nat) : Nat × Nat :=
  (Nat.sqrt (xLo * S27N), Nat.sqrt (xHi * S27N) + 1)

/-- Unboxed `Nat` (`< 2^63`) + small `Int` (`< 2^31`) interval Taylor recurrence for `Trig.integerTaylor false` (`0 ≤ x ≤ 3`). -/
def taylorCos27Aux (x2Lo x2Hi : Nat) : Nat → Nat × Nat × Int × Int
  | 0 => (S27N, S27N, (S27N : Int), (S27N : Int))
  | n + 1 =>
    let (mLo, mHi, sLo, sHi) := taylorCos27Aux x2Lo x2Hi n
    let fac : Nat := (2 * n + 1) * (2 * n + 2)
    let den : Nat := S27N * fac
    let nmLo : Nat := (mLo * x2Lo) / den
    let nmHi : Nat := (mHi * x2Hi + den - 1) / den
    if n % 2 == 0 then
      (nmLo, nmHi, sLo - (nmHi : Int), sHi - (nmLo : Int))
    else
      (nmLo, nmHi, sLo + (nmLo : Int), sHi + (nmHi : Int))

/-- Unboxed `Nat` (`< 2^63`) conservative bracket for `cosProposalFast` (`n = 10`) and `Trig.integerTaylor false ... 24`. -/
@[inline] def cos10Int27 (xLo xHi : Nat) : Int × Int :=
  let x2Lo : Nat := (xLo * xLo) / S27N
  let x2Hi : Nat := (xHi * xHi) / S27N + 1
  let (_, _, sLo, sHi) := taylorCos27Aux x2Lo x2Hi 10
  (sLo, sHi)

@[inline] def cos24Int27 (xLo xHi : Nat) : Int × Int :=
  let x2Lo : Nat := (xLo * xLo) / S27N
  let x2Hi : Nat := (xHi * xHi) / S27N + 1
  let (_, mHi, sLo, sHi) := taylorCos27Aux x2Lo x2Hi 10
  let den11 : Nat := S27N * 462
  let nmHi11 : Nat := (mHi * x2Hi + den11 - 1) / den11
  (sLo - (nmHi11 : Int), sHi)

def taylorSin27Aux (x1Lo x1Hi x2Lo x2Hi : Nat) : Nat → Nat × Nat × Int × Int
  | 0 => (x1Lo, x1Hi, (x1Lo : Int), (x1Hi : Int))
  | n + 1 =>
    let (mLo, mHi, sLo, sHi) := taylorSin27Aux x1Lo x1Hi x2Lo x2Hi n
    let fac : Nat := (2 * n + 2) * (2 * n + 3)
    let den : Nat := S27N * fac
    let nmLo : Nat := (mLo * x2Lo) / den
    let nmHi : Nat := (mHi * x2Hi + den - 1) / den
    if n % 2 == 0 then
      (nmLo, nmHi, sLo - (nmHi : Int), sHi - (nmLo : Int))
    else
      (nmLo, nmHi, sLo + (nmLo : Int), sHi + (nmHi : Int))

@[inline] def sin24Int27 (xLo xHi : Nat) : Int × Int :=
  if xHi == 0 then (0, 0)
  else
    let x2Lo : Nat := (xLo * xLo) / S27N
    let x2Hi : Nat := (xHi * xHi) / S27N + 1
    let (_, mHi, sLo, sHi) := taylorSin27Aux xLo xHi x2Lo x2Hi 10
    let den11 : Nat := S27N * 506
    let nmHi11 : Nat := (mHi * x2Hi + den11 - 1) / den11
    (sLo - (nmHi11 : Int), sHi)

def acosLut27 : Array Nat :=
  Array.ofFn fun k : Fin 257 =>
    let an := Trig.bisectAngle (k.val : Int) 256 0 (2 * Trig.angleScale) 42
    ((an : Int) * S27 / (Trig.angleScale : Int)).toNat

@[inline] def guessAngle27 (cMid : Nat) : Nat :=
  if cMid ≥ (252 * S27N) / 256 then
    if S27N ≤ cMid then 0 else Nat.sqrt (2 * (S27N - cMid) * S27N)
  else
    let sc : Nat := cMid * 256
    let k : Nat := min (sc / S27N) 255
    let frac : Nat := sc - k * S27N
    let y0 : Int := (acosLut27.getD k 0 : Int)
    let y1 : Int := (acosLut27.getD (k + 1) 0 : Int)
    max 0 (y0 + ((y1 - y0) * (frac : Int)) / S27) |>.toNat

def approxAngleBracket27 (c1 c2 : Nat) : Bool × Nat × Nat :=
  if c1 ≥ S27N then (true, 0, 0)
  else
    let cMid : Nat := min S27N ((c1 + c2) / 2)
    let x0 : Nat := guessAngle27 cMid
    let (cxLo, cxHi) := cos10Int27 x0 x0
    let (sxLo, _) := sin24Int27 x0 x0
    let cx : Int := (cxLo + cxHi) / 2
    let x1 : Nat :=
      if sxLo ≤ 1000 then x0
      else ((max 0 ((x0 : Int) + ((cx - (cMid : Int)) * S27) / sxLo)).toNat)
    let xLo : Nat := min (2 * S27N) (if x1 > 192 then x1 - 192 else 0)
    let xHi : Nat := min (2 * S27N) (x1 + 192)
    let (cLo_lo, _) := cos10Int27 (if xLo > 0 then xLo - 1 else 0) xLo
    let (_, cHi_hi) := cos10Int27 xHi (xHi + 1)
    if (c2 : Int) < cLo_lo && cHi_hi < (c1 : Int) then (true, xLo, xHi + 1)
    else (false, 0, 0)

@[inline] def approxAngleLo27 (c2 : Nat) : Nat :=
  if S27N ≤ c2 + 64 then 0
  else
    let x0 : Nat := guessAngle27 c2
    let (cxLo, cxHi) := cos10Int27 x0 x0
    let (sxLo, _) := sin24Int27 x0 x0
    let cx : Int := (cxLo + cxHi) / 2
    let x1 : Nat :=
      if sxLo ≤ 1000 then x0
      else ((max 0 ((x0 : Int) + ((cx - (c2 : Int)) * S27) / sxLo)).toNat)
    let sxN : Nat := if sxLo ≤ 1000 then 1000 else sxLo.toNat
    let margin : Nat := max 512 ((12 * S27N) / sxN)
    let xLo : Nat := min (if x1 > margin then x1 - margin else 0) ((3 * S27N) / 2)
    if xLo ≤ 1 then 0
    else
      let (cLo_lo, _) := cos10Int27 (xLo - 1) xLo
      if (c2 : Int) < cLo_lo then xLo else 0

def guessAngle (target : Int) (hi : Nat) : Nat :=
  if target ≥ (Trig.cosScale : Int) then 0
  else
    let target27 : Int := target / ((Trig.cosScale : Int) / S27)
    let x0 : Nat :=
      if target27 ≥ 0 then
        let tN : Nat := min S27N target27.toNat
        let x27 := guessAngle27 tN
        let (cxLo, cxHi) := cos10Int27 x27 x27
        let (sxLo, _) := sin24Int27 x27 x27
        let x1_27 : Int :=
          if sxLo ≤ 500 then (x27 : Int)
          else max 0 ((x27 : Int) + ((((cxLo + cxHi) / 2) - target27) * S27) / sxLo)
        ((x1_27 * (Trig.angleScale : Int)) / S27).toNat
      else
        let target18 : Int := target / 1000000000000
        let s18 : Int := 1000000000000000000
        let scaled : Int := (target18 + s18) * 128
        let k : Nat := if scaled < 0 then 0 else min (scaled / s18).toNat 255
        let frac : Int := scaled - (k : Int) * s18
        let y0 : Int := (acosLut.getD k 0 : Int)
        let y1 : Int := (acosLut.getD (k + 1) 0 : Int)
        let interp : Int := y0 + ((y1 - y0) * frac) / s18
        if interp < 0 then 0 else interp.toNat
    let x1 := min x0 hi
    let sx : Int :=
      if x1 ≤ 100000000000 then
        let xi : Int := (x1 : Int)
        xi * 1000000 - (xi * xi * xi) / 6000000000000000000
      else
        let x1_27 : Nat := (((x1 : Int) * S27) / (Trig.angleScale : Int)).toNat
        let (_, sxHi) := sin24Int27 x1_27 (x1_27 + 1)
        (sxHi * ((Trig.cosScale : Int) / (Trig.angleScale : Int))) / S27
    if sx ≤ 1000000000 then x1
    else
      let cx1 := cosProposalFast x1
      let d1 := (cx1 - target) / sx
      let nx1 : Int := (x1 : Int) + d1
      let x2 : Nat := if nx1 < 0 then 0 else min nx1.toNat hi
      if d1.natAbs ≤ 2 then x2
      else
        let cx2 := cosProposalFast x2
        let d2 := (cx2 - target) / sx
        let nx2 : Int := (x2 : Int) + d2
        let x3 : Nat := if nx2 < 0 then 0 else min nx2.toNat hi
        if d2.natAbs ≤ 2 then x3
        else
          let cx3 := cosProposalFast x3
          let d3 := (cx3 - target) / sx
          let nx3 : Int := (x3 : Int) + d3
          if nx3 < 0 then 0 else min nx3.toNat hi

def bisectLocalFast (target : Int) (lo hi : Nat) : Nat → Nat
  | 0 => hi
  | k + 1 =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if cosProposalFast mid ≤ target then bisectLocalFast target lo mid k
      else bisectLocalFast target mid hi k

/-- Certified exact replacement for `Trig.bisectAngle cNum cDen 0 hi 42` for `hi ≤ 2 * 10^12`. -/
@[noinline] def bisectAngleFast (cNum : Int) (cDen : Nat) (hi : Nat) : Nat :=
  if cDen == 0 || hi ≤ 1 || hi > 2 * Trig.angleScale then Trig.bisectAngle cNum cDen 0 hi 42
  else
    let target : Int := Int.fdiv (cNum * (Trig.cosScale : Int)) (cDen : Int)
    if cosProposalFast 0 ≤ target then 1
    else if target < cosProposalFast hi then hi
    else
      let g := min (guessAngle target hi) hi
      let cg := cosProposalFast g
      if cg ≤ target then
        if g > 0 && target < cosProposalFast (g - 1) then g
        else if g > 1 && cosProposalFast (g - 1) ≤ target && target < cosProposalFast (g - 2) then g - 1
        else
          let lo := if g > 16384 then g - 16384 else 0
          if target < cosProposalFast lo then bisectLocalFast target lo g 15
          else Trig.bisectAngle cNum cDen 0 hi 42
      else
        if g + 1 ≤ hi && cosProposalFast (g + 1) ≤ target then g + 1
        else if g + 2 ≤ hi && cosProposalFast (g + 2) ≤ target then g + 2
        else
          let hi' := min hi (g + 16384)
          if cosProposalFast hi' ≤ target then bisectLocalFast target g hi' 15
          else Trig.bisectAngle cNum cDen 0 hi 42

@[inline] def approxAngleNat (c : Q) : Nat :=
  if Q.le Q.one c then 0
  else bisectAngleFast c.num c.den (2 * Trig.angleScale)

@[inline] def proposeAngleFast (c : Q) : Q :=
  if Q.le Q.one c then Q.zero
  else Q.mkNorm ((bisectAngleFast c.num c.den (3 * Trig.angleScale / 2) + 2 : Nat) : Int) Trig.angleScale

@[inline] def angleCosFast (T : Bounds) (R : Q) : Q :=
  let r2 := Q.sq R
  let r2m1 := Q.sub r2 Q.one
  let tlo2 := Q.sq T.lo
  let thi2 := Q.sq T.hi
  if Q.le tlo2 r2m1 && Q.le r2m1 thi2 then
    Trig.lowerRoot (Q.sub Q.one (Q.div Q.one r2))
  else
    let ratioLo := Q.div (Q.add tlo2 r2m1) (Q.mul ⟨2, 1⟩ (Q.mul T.lo R))
    let ratioHi := Q.div (Q.add thi2 r2m1) (Q.mul ⟨2, 1⟩ (Q.mul T.hi R))
    Q.min ratioLo ratioHi

def angleRowFast (T : Bounds) (R : Q) : Q × Q :=
  let c := angleCosFast T R
  (c, proposeAngleFast c)

/-- Zero-GCD exact equivalent of `Interval.proposeBand` (`toRat` identical on all 7 fields). -/
def proposeBandFast (L H : Q) : Interval.Band :=
  let l := Q.max Q.zero L
  let h := Q.min ⟨4, 1⟩ H
  let loN := Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw h)).num (Q.subRaw Q.one (Q.div4Raw h)).den
  let hiN := Trig.lowerRootNat (Q.subRaw Q.one (Q.div4Raw l)).num (Q.subRaw Q.one (Q.div4Raw l)).den + 1
  let cuN := Trig.lowerRootNat h.num h.den + 1
  let lo : Q := ⟨(loN : Int), Trig.rootScale⟩
  let hi : Q := ⟨(hiN : Int), Trig.rootScale⟩
  let cu : Q := ⟨(cuN : Int), Trig.rootScale⟩
  let aLoN := approxAngleNat hi
  let aHiN := approxAngleNat lo
  let epsN : Nat := 10000000
  let aLo : Q := if aLoN > epsN then ⟨((aLoN - epsN : Nat) : Int), Trig.angleScale⟩ else Q.zero
  let aHi : Q := ⟨((aHiN + epsN : Nat) : Int), Trig.angleScale⟩
  ⟨l, h, cu, lo, hi, aLo, aHi⟩

/-- Recursive 80-bit fixed-point interval recurrence for `integerTaylor false xNum xDen n` (`0 ≤ x ≤ 3`). -/
def taylorCos80Aux (x2Lo x2Hi : Int) : Nat → Int × Int × Int × Int
  | 0 =>
    let s : Int := (1 : Int) <<< 80
    (s, s, s, s)
  | n + 1 =>
    let (tLo, tHi, sLo, sHi) := taylorCos80Aux x2Lo x2Hi n
    let scale : Int := (1 : Int) <<< 80
    let fac : Int := ((2 * n + 1 : Nat) : Int) * ((2 * n + 2 : Nat) : Int)
    let den : Int := scale * fac
    let (ntLo, ntHi) :=
      if n % 2 == 0 then
        (-((tHi * x2Hi + den - 1) / den), -((tLo * x2Lo) / den))
      else
        (((-tHi) * x2Lo) / den, ((-tLo) * x2Hi + den - 1) / den)
    (ntLo, ntHi, sLo + ntLo, sHi + ntHi)

def taylorCos80 (xNum : Int) (xDen : Nat) : Int × Int :=
  let scale : Int := (1 : Int) <<< 80
  let xd : Int := (xDen : Int)
  let x2Lo : Int := (xNum * xNum * scale) / (xd * xd)
  let (_, _, sLo, sHi) := taylorCos80Aux x2Lo (x2Lo + 1) 24
  (sLo, sHi)

def S54N : Nat := 18014398509481984

@[inline] def mulShift54DivLo (a b fac : Nat) : Nat :=
  let aHi := a / S27N
  let aLo := a % S27N
  let bHi := b / S27N
  let bLo := b % S27N
  let mid := aHi * bLo + aLo * bHi + (aLo * bLo) / S27N
  (aHi * bHi + mid / S27N) / fac

@[inline] def mulShift54DivHi (a b fac : Nat) : Nat :=
  let aHi := a / S27N
  let aLo := a % S27N
  let bHi := b / S27N
  let bLo := b % S27N
  let mid := aHi * bLo + aLo * bHi + (aLo * bLo + S27N - 1) / S27N
  (aHi * bHi + (mid + S27N - 1) / S27N + fac - 1) / fac

def taylorCos54Aux (x2Lo x2Hi : Nat) : Nat → Nat × Nat × Nat × Nat
  | 0 => (S54N, S54N, 5 * S54N, 5 * S54N)
  | n + 1 =>
    let (mLo, mHi, sOffLo, sOffHi) := taylorCos54Aux x2Lo x2Hi n
    let fac : Nat := (2 * n + 1) * (2 * n + 2)
    let nmLo := mulShift54DivLo mLo x2Lo fac
    let nmHi := mulShift54DivHi mHi x2Hi fac
    if n % 2 == 0 then
      (nmLo, nmHi, sOffLo - nmHi, sOffHi - nmLo)
    else
      (nmLo, nmHi, sOffLo + nmLo, sOffHi + nmHi)

@[inline] def cos54Off (xNum xDen : Nat) : Nat × Nat :=
  let x1Lo := (xNum * S54N) / xDen
  let x1Hi := x1Lo + 1
  let x2Lo := mulShift54DivLo x1Lo x1Lo 1
  let x2Hi := mulShift54DivHi x1Hi x1Hi 1
  let (_, mHi14, sOffLo14, sOffHi14) := taylorCos54Aux x2Lo x2Hi 14
  let nmHi15 := mulShift54DivHi mHi14 x2Hi 870
  (sOffLo14 - nmHi15, sOffHi14)

@[noinline] def cosLoGeFast (x c : Q) : Bool :=
  if x.num == 0 then
    decide (c.num * Trig.radianErrDen + (c.den : Int) ≤ (c.den : Int) * Trig.radianErrDen)
  else if x.num > 0 && x.den > 0 && x.num ≤ 3 * (x.den : Int) && c.den > 0 && c.num ≥ 0 && c.num ≤ 2 * (c.den : Int) then
    let (sOffLo, sOffHi) := cos54Off x.num.toNat x.den
    let cLo54 := (c.num.toNat * S54N) / c.den + 4 * S54N
    let cHi54 := cLo54 + 1
    if cHi54 + 1 ≤ sOffLo then true
    else if sOffHi + 1 ≤ cLo54 then false
    else
      let (sLo, sHi) := taylorCos80 x.num x.den
      let scale : Int := (1 : Int) <<< 80
      let lhs := (c.num * Trig.radianErrDen + (c.den : Int)) * scale
      let rhsDen := (c.den : Int) * Trig.radianErrDen
      if lhs ≤ sLo * rhsDen then true
      else if sHi * rhsDen < lhs then false
      else Trig.cosLoGe x c
  else Trig.cosLoGe x c

@[noinline] def cosHiLeFast (x c : Q) : Bool :=
  if x.num == 0 then
    decide ((c.den : Int) * Trig.radianErrDen ≤ c.num * Trig.radianErrDen - (c.den : Int))
  else if x.num > 0 && x.den > 0 && x.num ≤ 3 * (x.den : Int) && c.den > 0 && c.num ≥ 0 && c.num ≤ 2 * (c.den : Int) then
    let (sOffLo, sOffHi) := cos54Off x.num.toNat x.den
    let cLo54 := (c.num.toNat * S54N) / c.den + 4 * S54N
    let cHi54 := cLo54 + 1
    if sOffHi + 1 ≤ cLo54 then true
    else if cHi54 + 1 ≤ sOffLo then false
    else
      let (sLo, sHi) := taylorCos80 x.num x.den
      let scale : Int := (1 : Int) <<< 80
      let rhs := (c.num * Trig.radianErrDen - (c.den : Int)) * scale
      let lhsDen := (c.den : Int) * Trig.radianErrDen
      if sHi * lhsDen ≤ rhs then true
      else if rhs < sLo * lhsDen then false
      else Trig.cosHiLe x c
  else Trig.cosHiLe x c

@[noinline] def acosCheckFast (c u : Q) : Bool :=
  if Q.le Q.one c then decide (0 ≤ u.num)
  else if !(0 ≤ u.num && 2 * u.num ≤ 3 * (u.den : Int)) then false
  else if u.den == 0 || c.den == 0 || u.num == 0 || c.num < 0 then Trig.acosCheck c u
  else
    let (sOffLo, sOffHi) := cos54Off u.num.toNat u.den
    let cLo54 := (c.num.toNat * S54N) / c.den + 4 * S54N
    let cHi54 := cLo54 + 1
    if 4 * S54N ≤ sOffLo && sOffHi + 1 ≤ cLo54 then true
    else if cHi54 + 1 ≤ sOffLo then false
    else if 4 * S54N ≤ sOffLo then cosHiLeFast u c
    else Trig.acosCheck c u

@[inline] def angleRowCheckFast (cosVal upper : Q) (T : Bounds) (R : Q) : Bool :=
  if !Q.lt Q.zero R || !Q.lt Q.zero T.lo then false
  else
    let rc := Q.mulRaw R cosVal
    let p := Q.max T.lo (Q.min T.hi rc)
    let slope := Q.subRaw (Q.mulRaw ⟨2, 1⟩ p) (Q.mulRaw ⟨2, 1⟩ rc)
    let c0 := Q.subRaw (Q.subRaw (Q.sqRaw R) Q.one) (Q.sqRaw p)
    let tanLo := Q.addRaw (Q.mulRaw slope T.lo) c0
    let tanHi := Q.addRaw (Q.mulRaw slope T.hi) c0
    Q.le Q.zero tanLo && Q.le Q.zero tanHi && acosCheckFast cosVal upper

def validBandFast (v : Interval.Band) : Bool :=
  if !(Q.le Q.zero v.cu && Q.le v.hiSq (Q.sqRaw v.cu) &&
       Q.le Q.zero v.cLo && Q.le v.cLo Q.one && Q.le Q.zero v.cHi &&
       Q.le (Q.sqRaw v.cLo) (Q.subRaw Q.one (Q.div4Raw v.hiSq)) &&
       Q.le (Q.subRaw Q.one (Q.div4Raw v.loSq)) (Q.sqRaw v.cHi) &&
       Q.le Q.zero v.aLo && Q.le v.aLo ⟨3, 1⟩ &&
       Q.le Q.zero v.aHi && Q.le v.aHi ⟨3, 1⟩) then false
  else
    let okLo := v.aLo.num == 0 || cosLoGeFast v.aLo v.cHi
    if !okLo then false
    else cosHiLeFast v.aHi v.cLo

structure SinCache where
  lo : Array Q
  sqLo : Array Q
  sqHi : Array Q

def sinCache512 : SinCache :=
  let lo := Array.ofFn fun k : Fin 513 => Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512)
  let sqLo := Array.ofFn fun k : Fin 513 => Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw (Q.mkNorm (k.val : Int) 512)))
  let sqHi := Array.ofFn fun k : Fin 513 => Q.sqRaw (Trig.sinHiRaw (Q.mkNorm (k.val : Int) 512))
  { lo, sqLo, sqHi }

@[inline] def sinLoCached (x : Q) : Q :=
  if x.num ≥ 0 && x.den > 0 && 512 % x.den == 0 then
    let idx := x.num.toNat * (512 / x.den)
    if h : idx < sinCache512.lo.size then sinCache512.lo[idx] else Trig.sinLoRaw x
  else Trig.sinLoRaw x

@[inline] def sinSqLoCached (x : Q) : Q :=
  if x.num ≥ 0 && x.den > 0 && 512 % x.den == 0 then
    let idx := x.num.toNat * (512 / x.den)
    if h : idx < sinCache512.sqLo.size then sinCache512.sqLo[idx]
    else Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw x))
  else Q.sqRaw (Q.max Q.zero (Trig.sinLoRaw x))

@[inline] def sinSqHiCached (x : Q) : Q :=
  if x.num ≥ 0 && x.den > 0 && 512 % x.den == 0 then
    let idx := x.num.toNat * (512 / x.den)
    if h : idx < sinCache512.sqHi.size then sinCache512.sqHi[idx]
    else Q.sqRaw (Trig.sinHiRaw x)
  else Q.sqRaw (Trig.sinHiRaw x)

/-- Recursive 80-bit fixed-point interval recurrence for `Trig.integerTaylor true xNum xDen n` (`0 < x`). -/
def taylorSin80Aux (x1Lo x1Hi x2Lo x2Hi : Int) : Nat → Int × Int × Int × Int
  | 0 => (x1Lo, x1Hi, x1Lo, x1Hi)
  | n + 1 =>
    let (tLo, tHi, sLo, sHi) := taylorSin80Aux x1Lo x1Hi x2Lo x2Hi n
    let scale : Int := (1 : Int) <<< 80
    let fac : Int := ((2 * n + 2 : Nat) : Int) * ((2 * n + 3 : Nat) : Int)
    let den : Int := scale * fac
    let (ntLo, ntHi) :=
      if n % 2 == 0 then
        (-((tHi * x2Hi + den - 1) / den), -((tLo * x2Lo) / den))
      else
        (((-tHi) * x2Lo) / den, ((-tLo) * x2Hi + den - 1) / den)
    (ntLo, ntHi, sLo + ntLo, sHi + ntHi)

def taylorSin80 (xNum : Int) (xDen : Nat) : Int × Int :=
  let scale : Int := (1 : Int) <<< 80
  let xd : Int := (xDen : Int)
  let x1Lo : Int := (xNum * scale) / xd
  let x2Lo : Int := (xNum * xNum * scale) / (xd * xd)
  let (_, _, sLo, sHi) := taylorSin80Aux x1Lo (x1Lo + 1) x2Lo (x2Lo + 1) 24
  (sLo, sHi)

def scale56 : Nat := 72057594037927936
def scale56Z : Int := 72057594037927936

def sinLoBracketCore (x : Q) : Q × Q :=
  if x.num == 0 then
    (⟨-1, 1000000000000000000000⟩, ⟨-1, 1000000000000000000000⟩)
  else if x.num > 0 && x.den > 0 then
    let (sLo, sHi) := taylorSin80 x.num x.den
    let scale80 : Int := (1 : Int) <<< 80
    let m : Int := ((1 : Int) <<< 24) * Trig.radianErrDen
    let loNum := (sLo * Trig.radianErrDen - scale80) / m
    let hiNum := (sHi * Trig.radianErrDen - scale80 + m - 1) / m
    (⟨loNum, scale56⟩, ⟨hiNum, scale56⟩)
  else
    let r := Trig.sinLoRaw x
    (r, r)

def sinHiBracketCore (x : Q) : Q × Q :=
  if x.num == 0 then
    (⟨1, 1000000000000000000000⟩, ⟨1, 1000000000000000000000⟩)
  else if x.num > 0 && x.den > 0 then
    let (sLo, sHi) := taylorSin80 x.num x.den
    let scale80 : Int := (1 : Int) <<< 80
    let m : Int := ((1 : Int) <<< 24) * Trig.radianErrDen
    let loNum := (sLo * Trig.radianErrDen + scale80) / m
    let hiNum := (sHi * Trig.radianErrDen + scale80 + m - 1) / m
    (⟨loNum, scale56⟩, ⟨hiNum, scale56⟩)
  else
    let r := Trig.sinHiRaw x
    (r, r)

@[inline] def sinSqBracketCore (lb ub : Q) : Q × Q :=
  let lb0 := Q.max Q.zero lb
  let ub0 := Q.max Q.zero ub
  if lb0.den == scale56 && ub0.den == scale56 && 0 ≤ lb0.num && lb0.num ≤ ub0.num then
    let loNum := (lb0.num * lb0.num) / scale56Z
    let hiNum := (ub0.num * ub0.num + scale56Z - 1) / scale56Z
    (⟨loNum, scale56⟩, ⟨hiNum, scale56⟩)
  else if Q.le Q.zero lb0 && Q.le lb0 ub0 then
    (Q.sqRaw lb0, Q.sqRaw ub0)
  else
    (Q.sqRaw lb0, Q.sqRaw ub0)

@[inline] def sinSqHiBracketCore (x : Q) : Q × Q :=
  let (a, b) := sinHiBracketCore x
  if Q.le Q.zero a && Q.le a b then sinSqBracketCore a b
  else
    let r := Q.sqRaw (Trig.sinHiRaw x)
    (r, r)

structure SinBracketCache where
  lo : Array (Q × Q)
  sqLo : Array (Q × Q)
  sqHi : Array (Q × Q)

def sinBracketCache512 : SinBracketCache :=
  let lo := Array.ofFn fun k : Fin 513 => sinLoBracketCore (Q.mkNorm (k.val : Int) 512)
  let sqLo := Array.ofFn fun k : Fin 513 =>
    let (a, b) := sinLoBracketCore (Q.mkNorm (k.val : Int) 512)
    sinSqBracketCore a b
  let sqHi := Array.ofFn fun k : Fin 513 =>
    sinSqHiBracketCore (Q.mkNorm (k.val : Int) 512)
  { lo, sqLo, sqHi }

@[inline] def sinLoBracket (x : Q) : Q × Q :=
  if x.num ≥ 0 && x.den > 0 && 512 % x.den == 0 then
    let idx := x.num.toNat * (512 / x.den)
    if h : idx < sinBracketCache512.lo.size then sinBracketCache512.lo[idx]
    else sinLoBracketCore x
  else sinLoBracketCore x

@[inline] def sinSqLoBracket (x : Q) : Q × Q :=
  if x.num ≥ 0 && x.den > 0 && 512 % x.den == 0 then
    let idx := x.num.toNat * (512 / x.den)
    if h : idx < sinBracketCache512.sqLo.size then sinBracketCache512.sqLo[idx]
    else
      let (a, b) := sinLoBracketCore x
      sinSqBracketCore a b
  else
    let (a, b) := sinLoBracketCore x
    sinSqBracketCore a b

@[inline] def sinSqHiBracket (x : Q) : Q × Q :=
  if x.num ≥ 0 && x.den > 0 && 512 % x.den == 0 then
    let idx := x.num.toNat * (512 / x.den)
    if h : idx < sinBracketCache512.sqHi.size then sinBracketCache512.sqHi[idx]
    else sinSqHiBracketCore x
  else sinSqHiBracketCore x

@[inline] def mul27NNLo (aLo aHi : Nat) (bLo bHi : Int) : Int :=
  let _ := bHi
  if bLo < 0 then -(((aHi * (-bLo).toNat + S27N - 1) / S27N : Nat) : Int)
  else (((aLo * bLo.toNat) / S27N : Nat) : Int)

@[inline] def mul27NNHi (aLo aHi : Nat) (bLo bHi : Int) : Int :=
  let _ := bLo
  if bHi < 0 then -(((aLo * (-bHi).toNat) / S27N : Nat) : Int)
  else (((aHi * bHi.toNat) / S27N + 1 : Nat) : Int)

@[inline] def turnStopFastReject27 (extra ca cb : Q) (T : Bounds) : Bool :=
  if extra.den == 0 || ca.den == 0 || cb.den == 0 || T.lo.den == 0 then false
  else if ca.num < 0 || cb.num < 0 then false
  else
    let (_, ca2) := qTo27Nat ca
    let (_, cb2) := qTo27Nat cb
    let uALo := approxAngleLo27 ca2
    let uBLo := approxAngleLo27 cb2
    let ext1 : Int := (extra.num * S27) / (extra.den : Int)
    let tLo2 : Int := (T.lo.num * S27) / (T.lo.den : Int) + 1
    tLo2 ≤ (uALo : Int) + (uBLo : Int) + ext1

def turnStopFastCached (extra : Q) (V W T : Bounds) (C : Interval.VWCached) : Bool × Interval.VWCached :=
  if !Q.lt extra T.lo then (false, C)
  else if C.angState == 3 then (false, C)
  else if C.angState == 2 then (Q.lt (Q.addRaw C.angSum extra) T.lo, C)
  else if C.angState == 1 then
    if !Q.lt (Q.addRaw C.angSum extra) T.lo then (false, C)
    else if angleRowCheckFast C.ca C.ua V Interval.chordQ && angleRowCheckFast C.cb C.ub W Interval.chordQ then
      (true, { C with angState := 2 })
    else (false, { C with angState := 3 })
  else
    let ca := angleCosFast V Interval.chordQ
    let cb := angleCosFast W Interval.chordQ
    if turnStopFastReject27 extra ca cb T then (false, C)
    else
      let ua := proposeAngleFast ca
      let ub := proposeAngleFast cb
      let s := Q.addRaw ua ub
      let C1 := { C with angState := 1, ca := ca, ua := ua, cb := cb, ub := ub, angSum := s }
      if !Q.lt (Q.addRaw s extra) T.lo then (false, C1)
      else if angleRowCheckFast ca ua V Interval.chordQ && angleRowCheckFast cb ub W Interval.chordQ then
        (true, { C1 with angState := 2 })
      else (false, { C1 with angState := 3 })

@[noinline] def matrixLeafFastExact (rate intercept : Q) (V T : Bounds) (C1 : Interval.VWCached) : Bool :=
  let _ := V
  let low := Q.addRaw C1.dlSq (Q.mulRaw C1.vwLo4 (sinSqLoCached (Q.half T.lo)))
  if Q.lt ⟨4, 1⟩ low then true
  else
    let high := Q.addRaw C1.duSq (Q.mulRaw C1.vwHi4 (sinSqHiCached (Q.half T.hi)))
    let b := proposeBandFast low high
    let sHi := sinLoCached T.hi
    let bp := Q.addRaw (Bounds.scaleLoRaw T C1.cSlope) (Q.mulRaw C1.vwLoHalf (Q.subRaw sHi T.hi))
    Q.le (Q.addRaw (Interval.costBand rate b) intercept) bp && validBandFast b

def pi27LoN : Nat := ((Interval.piHi.num * S27) / (Interval.piHi.den : Int)).toNat
def pi27HiN : Nat := pi27LoN + 1
def shortPi27LoN : Nat := (3927 * S27N) / 1250
def shortPi27HiN : Nat := shortPi27LoN + 1

structure BandAngles27 where
  cLo1 : Nat
  cLo2 : Nat
  cHi1 : Nat
  cHi2 : Nat
  cu1 : Nat
  cu2 : Nat
  aLo1 : Nat
  aLo2 : Nat
  aHi1 : Nat
  aHi2 : Nat

@[inline] def approxBandAngles27 (cLo1 cLo2 cHi1 cHi2 cu1 cu2 : Nat) : Option BandAngles27 :=
  let (okALo, uALo1, uALo2) := approxAngleBracket27 cHi1 cHi2
  let (okAHi, uAHi1, uAHi2) := approxAngleBracket27 cLo1 cLo2
  if !okALo || !okAHi then none
  else
    let aLo1 : Nat := if uALo1 > 1343 then uALo1 - 1343 else 0
    let aLo2 : Nat := if uALo2 > 1342 then uALo2 - 1342 else 0
    let aHi1 : Nat := uAHi1 + 1342
    let aHi2 : Nat := uAHi2 + 1343
    some ⟨cLo1, cLo2, cHi1, cHi2, cu1, cu2, aLo1, aLo2, aHi1, aHi2⟩

@[inline] def computeBandAngles27 (lLo lHi hLo hHi : Nat) : Option BandAngles27 :=
  let (cLo1, cLo2) := sqrt27Nat (S27N - (hHi + 3) / 4) (S27N - hLo / 4)
  let (cHi1, cHi2raw) := sqrt27Nat (S27N - (lHi + 3) / 4) (S27N - lLo / 4)
  let cHi2 : Nat := cHi2raw + 1
  let (cu1, cu2raw) := sqrt27Nat hLo hHi
  let cu2 : Nat := cu2raw + 1
  approxBandAngles27 cLo1 cLo2 cHi1 cHi2 cu1 cu2

@[inline] def zl27Bounds (dlLo dlHi vlLo vlHi tLo1 tLo2 : Nat) : Nat × Nat :=
  let (sql1, sql2) := sin24Int27 (tLo1 / 2) (tLo2 / 2 + 1)
  let slLo0 : Nat := if sql1 ≤ 1 then 0 else (sql1 - 1).toNat
  let slHi0 : Nat := if sql2 ≤ 0 then 0 else sql2.toNat
  let slLo : Nat := (slLo0 * slLo0) / S27N
  let slHi : Nat := (slHi0 * slHi0) / S27N + 1
  (dlLo + (vlLo * slLo) / S27N, dlHi + (vlHi * slHi) / S27N + 2)

@[inline] def zu27Bounds (duLo duHi vhLo vhHi tHi1 tHi2 : Nat) : Nat × Nat :=
  let (sqh1, sqh2) := sin24Int27 (tHi1 / 2) (tHi2 / 2 + 1)
  let shLo0 : Nat := if sqh1 ≤ 0 then 0 else sqh1.toNat
  let shHi0 : Nat := if sqh2 < 0 then 0 else sqh2.toNat + 1
  let shLo : Nat := (shLo0 * shLo0) / S27N
  let shHi : Nat := (shHi0 * shHi0) / S27N + 1
  (duLo + (vhLo * shLo) / S27N, duHi + (vhHi * shHi) / S27N + 2)

@[inline] def basePrice27Bounds (T : Bounds) (C1 : Interval.VWCached) (tHi1 tHi2 : Nat) : Int × Int :=
  let (stLo, stHi) := sin24Int27 tHi1 tHi2
  let sp := Bounds.scaleLoRaw T C1.cSlope
  let (sp1, sp2) := qTo27 sp
  let (vwH1, vwH2) := qTo27Nat C1.vwLoHalf
  let dLo : Int := stLo - 1 - (tHi2 : Int)
  let dHi : Int := stHi - (tHi1 : Int)
  (sp1 + mul27NNLo vwH1 vwH2 dLo dHi, sp2 + mul27NNHi vwH1 vwH2 dLo dHi)

@[inline] def leafPriceCosCheck27 (cLo1 cHi2 aLo1 aLo2 aHi1 aHi2 : Nat)
    (costLo costHi bpLo bpHi : Int) : Option Bool :=
  if bpHi < costLo then some false
  else if costHi ≤ bpLo then
    if aLo2 ≤ 3 * S27N && aHi2 ≤ 3 * S27N then
      let (cvLo, _) := cos24Int27 aLo1 aLo2
      let (_, cvHi) := cos24Int27 aHi1 aHi2
      if (aLo2 == 0 || (cHi2 : Int) + 1 ≤ cvLo) && (cvHi + 1 ≤ (cLo1 : Int)) then some true
      else none
    else none
  else none

@[inline] def matrixLeafFast27Cost (rate intercept : Q) (T : Bounds) (C1 : Interval.VWCached)
    (tHi1 tHi2 : Nat) (ba : BandAngles27) : Option Bool :=
  let (rate1, rate2) := qTo27Nat rate
  let (fee1, fee2) := qTo27 intercept
  let acLo : Nat := (ba.cu1 * (S27N + ba.cHi1)) / (2 * S27N) + (rate1 * ba.aHi1) / S27N
  let acHi : Nat := (ba.cu2 * (S27N + ba.cHi2)) / (2 * S27N) + (rate2 * ba.aHi2) / S27N + 2
  let obLo : Nat := (ba.cu1 * (S27N - min S27N ba.cLo2)) / (2 * S27N) + (rate1 * (pi27LoN - ba.aLo2)) / S27N
  let obHi : Nat := (ba.cu2 * (S27N - min S27N ba.cLo1)) / (2 * S27N) + (rate2 * (pi27HiN - min pi27HiN ba.aLo1)) / S27N + 2
  let lhsLo : Int := (max acLo obLo : Int) + fee1
  let lhsHi : Int := (max acHi obHi : Int) + fee2
  let (bpLo, bpHi) := basePrice27Bounds T C1 tHi1 tHi2
  leafPriceCosCheck27 ba.cLo1 ba.cHi2 ba.aLo1 ba.aLo2 ba.aHi1 ba.aHi2 lhsLo lhsHi bpLo bpHi

@[inline] def matrixLeafFast27Tail (rate intercept : Q) (T : Bounds) (C1 : Interval.VWCached)
    (tHi1 tHi2 lLo lHi hLo hHi : Nat) : Option Bool :=
  (computeBandAngles27 lLo lHi hLo hHi).bind fun ba =>
    if pi27LoN < ba.aLo2 then none
    else matrixLeafFast27Cost rate intercept T C1 tHi1 tHi2 ba

@[inline] def matrixLeafFast27Body (rate intercept : Q) (T : Bounds) (C1 : Interval.VWCached)
    (dlLo dlHi duLo duHi vlLo vlHi vhLo vhHi tLo1 tLo2 tHi1 tHi2 : Nat) : Option Bool :=
  let (lowLo, lowHi) := zl27Bounds dlLo dlHi vlLo vlHi tLo1 tLo2
  if 4 * S27N < lowLo then some true
  else if 4 * S27N < lowHi then none
  else
    let (hiLo, hiHi) := zu27Bounds duLo duHi vhLo vhHi tHi1 tHi2
    let lHi : Nat := min (4 * S27N) lowHi
    let hLo : Nat := min (4 * S27N) hiLo
    let hHi : Nat := min (4 * S27N) hiHi
    if hHi < hLo || lHi < lowLo then none
    else matrixLeafFast27Tail rate intercept T C1 tHi1 tHi2 lowLo lHi hLo hHi

def matrixLeafFast27 (rate intercept : Q) (T : Bounds) (C1 : Interval.VWCached) : Option Bool :=
  if rate.den == 0 || intercept.den == 0 || T.lo.den == 0 || T.hi.den == 0 ||
     C1.dlSq.den == 0 || C1.duSq.den == 0 || C1.vwLo4.den == 0 || C1.vwHi4.den == 0 ||
     C1.vwLoHalf.den == 0 || C1.cSlope.den == 0 then none
  else if C1.dlSq.num < 0 || C1.duSq.num < 0 || C1.vwLo4.num < 0 || C1.vwHi4.num < 0 ||
          C1.vwLoHalf.num < 0 || T.lo.num < 0 || T.hi.num < 0 || rate.num < 0 then none
  else
    let (dlLo, dlHi) := qTo27Nat C1.dlSq
    let (duLo, duHi) := qTo27Nat C1.duSq
    let (vlLo, vlHi) := qTo27Nat C1.vwLo4
    let (vhLo, vhHi) := qTo27Nat C1.vwHi4
    let (tLo1, tLo2) := qTo27Nat T.lo
    let (tHi1, tHi2) := qTo27Nat T.hi
    if S27N + 1 < tHi2 || S27N + 1 < tLo2 then none
    else matrixLeafFast27Body rate intercept T C1 dlLo dlHi duLo duHi vlLo vlHi vhLo vhHi tLo1 tLo2 tHi1 tHi2

def matrixLeafFastCached (extra rate intercept : Q) (V W T : Bounds) (C : Interval.VWCached) :
    Bool × Interval.VWCached :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one && Q.le Q.zero rate) then
    (false, C)
  else
    let (ts, C1) := turnStopFastCached extra V W T C
    if ts then (true, C1)
    else if !Q.le Q.zero C1.vwHi4 then (matrixLeafFastExact rate intercept V T C1, C1)
    else
      match matrixLeafFast27 rate intercept T C1 with
      | some res => (res, C1)
      | none => (matrixLeafFastExact rate intercept V T C1, C1)

def matrixRunFastAux (extra rate slope intercept : Q) (V W T : Bounds) (C : Interval.VWCached) : Nat → Bool
  | 0 => (matrixLeafFastCached extra rate intercept V W T C).1
  | k + 1 =>
    let (ok, C1) := matrixLeafFastCached extra rate intercept V W T C
    if ok then true
    else
      let dV := Q.subRaw V.hi V.lo
      let dW := Q.subRaw W.hi W.lo
      let dT := Q.subRaw T.hi T.lo
      if Q.le (Q.max dV dW) (Q.mulRaw ⟨3, 1⟩ dT) then
        let tm := Q.mid T.lo T.hi
        matrixRunFastAux extra rate slope intercept V W ⟨T.lo, tm⟩ C1 k &&
        matrixRunFastAux extra rate slope intercept V W ⟨tm, T.hi⟩ C1 k
      else if Q.le dW dV then
        let vm := Q.mid V.lo V.hi
        let vl : Bounds := ⟨V.lo, vm⟩
        let vr : Bounds := ⟨vm, V.hi⟩
        matrixRunFastAux extra rate slope intercept vl W T (Interval.mkVWCached slope vl W) k &&
        matrixRunFastAux extra rate slope intercept vr W T (Interval.mkVWCached slope vr W) k
      else
        let wm := Q.mid W.lo W.hi
        let wl : Bounds := ⟨W.lo, wm⟩
        let wr : Bounds := ⟨wm, W.hi⟩
        matrixRunFastAux extra rate slope intercept V wl T (Interval.mkVWCached slope V wl) k &&
        matrixRunFastAux extra rate slope intercept V wr T (Interval.mkVWCached slope V wr) k

@[noinline] def matrixRunFast (extra rate slope intercept : Q) (V W T : Bounds) (k : Nat) : Bool :=
  matrixRunFastAux extra rate slope intercept V W T (Interval.mkVWCached slope V W) k

@[inline] def zlFastCached (C : Interval.VWCached) (T : Bounds) : Q :=
  Q.addRaw C.dlSq (Q.mulRaw C.vwLo4 (sinSqLoCached (Q.half T.lo)))

@[inline] def zuFastCached (C : Interval.VWCached) (T : Bounds) : Q :=
  Q.addRaw C.duSq (Q.mulRaw C.vwHi4 (sinSqHiCached (Q.half T.hi)))

@[inline] def basePriceFastCached (C : Interval.VWCached) (T : Bounds) : Q :=
  Q.addRaw (Bounds.scaleLoRaw T C.cSlope) (Q.mulRaw C.vwLoHalf (Q.subRaw (sinLoCached T.hi) T.hi))

@[noinline] def marketTestFastExact (g : Bool) (rateQ feeQ : Q)
    (T : Bounds) (C1 : Interval.VWCached) : Bool :=
  let L := zlFastCached C1 T
  if Q.lt ⟨16, 1⟩ L then true
  else
    let H := zuFastCached C1 T
    if g && Q.le H ⟨9, 1⟩ then true
    else
      let lowSq := Q.max (if g then ⟨9, 1⟩ else Q.zero) L
      let b := proposeBandFast (Q.div4Raw lowSq) (Q.div4Raw H)
      let top := Q.subRaw (basePriceFastCached C1 T) feeQ
      if !g && Q.le H ⟨25, 4⟩ then
        let fc := Q.max (Q.addRaw (Q.mulRaw ⟨2, 1⟩ (Q.mulRaw b.cu b.cHi)) (Q.mulRaw rateQ (Q.mulRaw ⟨2, 1⟩ b.aHi)))
                        (Q.mulRaw rateQ ⟨3927, 1250⟩)
        Q.le fc top && validBandFast b
      else
        let dlVal := Trig.lowerRoot (Q.max Q.zero lowSq)
        Interval.bridgePriceCheck rateQ dlVal top b

@[inline] def marketTestFast27Fc (rate1 rate2 : Nat) (topLo topHi : Int) (ba : BandAngles27) : Option Bool :=
  let fcLo : Int := ((max ((2 * ba.cu1 * ba.cHi1) / S27N + (2 * rate1 * ba.aHi1) / S27N) ((rate1 * shortPi27LoN) / S27N)) : Int)
  let fcHi : Int := ((max ((2 * ba.cu2 * ba.cHi2) / S27N + 1 + (2 * rate2 * ba.aHi2) / S27N + 1) ((rate2 * shortPi27HiN) / S27N + 1)) : Int)
  leafPriceCosCheck27 ba.cLo1 ba.cHi2 ba.aLo1 ba.aLo2 ba.aHi1 ba.aHi2 fcLo fcHi topLo topHi

@[inline] def marketTestFast27Ceil (lowSqLo lowSqHi rate1 rate2 : Nat) (topLo topHi : Int)
    (ba : BandAngles27) : Option Bool :=
  let (dl1, dl2) := sqrt27Nat lowSqLo lowSqHi
  let frontLo : Int := (((2 * ba.cu1 * ba.cHi1) / S27N + (2 * rate1 * ba.aHi1) / S27N : Nat) : Int)
  let frontHi : Int := (((2 * ba.cu2 * ba.cHi2) / S27N + 1 + (2 * rate2 * ba.aHi2) / S27N + 1 : Nat) : Int)
  let midLo : Int := (((rate1 * shortPi27LoN) / S27N : Nat) : Int)
  let midHi : Int := (((rate2 * shortPi27HiN) / S27N + 1 : Nat) : Int)
  let tailSpan1 : Int := (2 * (shortPi27LoN : Int)) - 2 * (ba.aLo2 : Int)
  let tailSpan2 : Int := (2 * (shortPi27HiN : Int)) - 2 * (ba.aLo1 : Int)
  let backLo : Int :=
    if dl2 ≤ 2 * S27N then (((rate1 * (2 * shortPi27LoN)) / S27N : Nat) : Int)
    else
      let subTerm : Int := ((((((dl2 - 2 * S27N) * dl2) / S27N + 1) * ba.cLo2) / (2 * S27N) + 1 : Nat) : Int)
      min (((rate1 * (2 * shortPi27LoN)) / S27N : Nat) : Int) (mul27NNLo rate1 rate2 tailSpan1 tailSpan2 - subTerm)
  let backHi : Int :=
    if 2 * S27N < dl1 then
      let subTerm : Int := ((((((dl1 - 2 * S27N) * dl1) / S27N) * ba.cLo1) / (2 * S27N) : Nat) : Int)
      mul27NNHi rate1 rate2 tailSpan1 tailSpan2 - subTerm
    else (((rate2 * (2 * shortPi27HiN)) / S27N + 1 : Nat) : Int)
  let ceilLo := max frontLo (max midLo backLo)
  let ceilHi := max frontHi (max midHi backHi)
  leafPriceCosCheck27 ba.cLo1 ba.cHi2 ba.aLo1 ba.aLo2 ba.aHi1 ba.aHi2 ceilLo ceilHi topLo topHi

@[inline] def marketTestFast27Tail (g : Bool) (rateQ feeQ : Q) (T : Bounds) (C1 : Interval.VWCached)
    (tHi1 tHi2 lowSqLo lowSqHi Hlo Hhi lLo lHi hLo hHi : Nat) : Option Bool :=
  (computeBandAngles27 lLo lHi hLo hHi).bind fun ba =>
    let (rate1, rate2) := qTo27Nat rateQ
    let (fee1, fee2) := qTo27 feeQ
    let (bpLo, bpHi) := basePrice27Bounds T C1 tHi1 tHi2
    let topLo : Int := bpLo - fee2
    let topHi : Int := bpHi - fee1
    let q25 : Nat := (25 * S27N) / 4
    if !g && Hhi ≤ q25 then
      marketTestFast27Fc rate1 rate2 topLo topHi ba
    else if !g && Hlo ≤ q25 then none
    else
      marketTestFast27Ceil lowSqLo lowSqHi rate1 rate2 topLo topHi ba

@[inline] def marketTestFast27Body (g : Bool) (rateQ feeQ : Q) (T : Bounds) (C1 : Interval.VWCached)
    (dlLo dlHi duLo duHi vlLo vlHi vhLo vhHi tLo1 tLo2 tHi1 tHi2 : Nat) : Option Bool :=
  let (Llo, Lhi) := zl27Bounds dlLo dlHi vlLo vlHi tLo1 tLo2
  if 16 * S27N < Llo then some true
  else if 16 * S27N < Lhi then none
  else
    let (Hlo, Hhi) := zu27Bounds duLo duHi vhLo vhHi tHi1 tHi2
    if g && Hhi ≤ 9 * S27N then some true
    else if g && Hlo ≤ 9 * S27N then none
    else
      let lowSqLo : Nat := max (if g then 9 * S27N else 0) Llo
      let lowSqHi : Nat := max (if g then 9 * S27N else 0) Lhi
      let lLo : Nat := lowSqLo / 4
      let lHi : Nat := min (4 * S27N) ((lowSqHi + 3) / 4)
      let hLo : Nat := min (4 * S27N) (Hlo / 4)
      let hHi : Nat := min (4 * S27N) ((Hhi + 3) / 4)
      if hHi < hLo || lHi < lLo then none
      else marketTestFast27Tail g rateQ feeQ T C1 tHi1 tHi2 lowSqLo lowSqHi Hlo Hhi lLo lHi hLo hHi

def marketTestFast27 (g : Bool) (rateQ feeQ : Q) (T : Bounds) (C1 : Interval.VWCached) : Option Bool :=
  if rateQ.den == 0 || feeQ.den == 0 || T.lo.den == 0 || T.hi.den == 0 ||
     C1.dlSq.den == 0 || C1.duSq.den == 0 || C1.vwLo4.den == 0 || C1.vwHi4.den == 0 ||
     C1.vwLoHalf.den == 0 || C1.cSlope.den == 0 then none
  else if C1.dlSq.num < 0 || C1.duSq.num < 0 || C1.vwLo4.num < 0 || C1.vwHi4.num < 0 ||
          C1.vwLoHalf.num < 0 || T.lo.num < 0 || T.hi.num < 0 || rateQ.num < 0 then none
  else
    let (dlLo, dlHi) := qTo27Nat C1.dlSq
    let (duLo, duHi) := qTo27Nat C1.duSq
    let (vlLo, vlHi) := qTo27Nat C1.vwLo4
    let (vhLo, vhHi) := qTo27Nat C1.vwHi4
    let (tLo1, tLo2) := qTo27Nat T.lo
    let (tHi1, tHi2) := qTo27Nat T.hi
    if (3 * S27N) / 2 + 1 < tHi2 || (3 * S27N) / 2 + 1 < tLo2 then none
    else marketTestFast27Body g rateQ feeQ T C1 dlLo dlHi duLo duHi vlLo vlHi vhLo vhHi tLo1 tLo2 tHi1 tHi2

def marketTestFastCached (g : Bool) (extQ rateQ feeQ : Q)
    (V W T : Bounds) (C : Interval.VWCached) : Bool × Interval.VWCached :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi ⟨3, 2⟩) then (false, C)
  else
    let (ts, C1) := turnStopFastCached extQ V W T C
    if ts then (true, C1)
    else if !Q.le Q.zero C1.vwHi4 then (marketTestFastExact g rateQ feeQ T C1, C1)
    else
      match marketTestFast27 g rateQ feeQ T C1 with
      | some res => (res, C1)
      | none => (marketTestFastExact g rateQ feeQ T C1, C1)

def marketRunFastAux (g : Bool) (extQ rateQ slopeQ feeQ : Q)
    (V W T : Bounds) (C : Interval.VWCached) : Nat → Bool
  | 0 => (marketTestFastCached g extQ rateQ feeQ V W T C).1
  | k + 1 =>
    let (ok, C1) := marketTestFastCached g extQ rateQ feeQ V W T C
    if ok then true
    else
      let dV := Q.subRaw V.hi V.lo
      let dW := Q.subRaw W.hi W.lo
      let dT := Q.subRaw T.hi T.lo
      if Q.le (Q.max dV dW) (Q.mulRaw ⟨3, 1⟩ dT) then
        let tm := Q.mid T.lo T.hi
        marketRunFastAux g extQ rateQ slopeQ feeQ V W ⟨T.lo, tm⟩ C1 k &&
        marketRunFastAux g extQ rateQ slopeQ feeQ V W ⟨tm, T.hi⟩ C1 k
      else if Q.le dW dV then
        let vm := Q.mid V.lo V.hi
        let vl : Bounds := ⟨V.lo, vm⟩
        let vr : Bounds := ⟨vm, V.hi⟩
        marketRunFastAux g extQ rateQ slopeQ feeQ vl W T (Interval.mkVWCached slopeQ vl W) k &&
        marketRunFastAux g extQ rateQ slopeQ feeQ vr W T (Interval.mkVWCached slopeQ vr W) k
      else
        let wm := Q.mid W.lo W.hi
        let wl : Bounds := ⟨W.lo, wm⟩
        let wr : Bounds := ⟨wm, W.hi⟩
        marketRunFastAux g extQ rateQ slopeQ feeQ V wl T (Interval.mkVWCached slopeQ V wl) k &&
        marketRunFastAux g extQ rateQ slopeQ feeQ V wr T (Interval.mkVWCached slopeQ V wr) k

@[noinline] def marketRunFast (g : Bool) (extQ rateQ slopeQ feeQ : Q)
    (V W T : Bounds) (k : Nat) : Bool :=
  marketRunFastAux g extQ rateQ slopeQ feeQ V W T (Interval.mkVWCached slopeQ V W) k

structure FineBin where
  node : Q
  ord : Array Q
  inc : Array Q

structure FineEnc where
  b0 : Bounds
  b1 : Bounds
  b2 : Bounds
  b3 : Bounds
  b4 : Bounds
  b5 : Bounds
  b6 : Bounds
  b7 : Bounds

@[inline] def fineScaleBounds (b : Bounds) (c : Q) : Bounds :=
  let p1 := Q.mulRaw b.lo c
  let p2 := Q.mulRaw b.hi c
  ⟨Q.min p1 p2, Q.max p1 p2⟩

@[inline] def fineEnclosure (bin : FineBin) (k : Nat) (V : Bounds) : Bounds :=
  let o := bin.ord.getD k Q.zero
  let m := bin.inc.getD k Q.zero
  let vShift : Bounds := ⟨Q.sub V.lo bin.node, Q.sub V.hi bin.node⟩
  let sc := fineScaleBounds vShift m
  ⟨Q.addRaw o sc.lo, Q.addRaw o sc.hi⟩

@[inline] def mkFineEnc (bin : FineBin) (V : Bounds) : FineEnc :=
  let vlo := Q.sub V.lo bin.node
  let vhi := Q.sub V.hi bin.node
  let vShift : Bounds := ⟨vlo, vhi⟩
  let enc := fun k =>
    let o := bin.ord.getD k Q.zero
    let m := bin.inc.getD k Q.zero
    let sc := fineScaleBounds vShift m
    ⟨Q.addRaw o sc.lo, Q.addRaw o sc.hi⟩
  ⟨enc 0, enc 1, enc 2, enc 3, enc 4, enc 5, enc 6, enc 7⟩

@[inline] def fineJumpFeeEnc (minQ : Q) (eI eJ : FineEnc) : Q :=
  Q.subRaw (Q.subRaw minQ eI.b7.lo) eJ.b7.lo

@[inline] def fineDiffPair (aLo aHi bLo bHi : Bounds) : Q :=
  Q.max (Q.subRaw aHi.hi bLo.lo) (Q.subRaw bHi.hi aLo.lo)

@[inline] def fineOrdinaryFeeEnc (eI eJ : FineEnc) : Q :=
  let f0 := Q.max ⟨-200, 1⟩ (fineDiffPair eI.b0 eI.b1 eJ.b0 eJ.b1)
  let f1 := Q.max f0 (fineDiffPair eI.b1 eI.b2 eJ.b1 eJ.b2)
  let f2 := Q.max f1 (fineDiffPair eI.b2 eI.b3 eJ.b2 eJ.b3)
  let f3 := Q.max f2 (fineDiffPair eI.b3 eI.b4 eJ.b3 eJ.b4)
  let f4 := Q.max f3 (fineDiffPair eI.b4 eI.b5 eJ.b4 eJ.b5)
  let f5 := Q.max f4 (fineDiffPair eI.b5 eI.b6 eJ.b5 eJ.b6)
  Q.max f5 (fineDiffPair eI.b6 eI.b7 eJ.b6 eJ.b7)

@[inline] def fineFeeEnc (jump : Bool) (minQ : Q) (eI eJ : FineEnc) : Q :=
  if jump then fineJumpFeeEnc minQ eI eJ else fineOrdinaryFeeEnc eI eJ

@[inline] def fineFee (jump : Bool) (minQ : Q) (bi bj : FineBin) (V W : Bounds) : Q :=
  fineFeeEnc jump minQ (mkFineEnc bi V) (mkFineEnc bj W)

def fineRunFastAux (jump : Bool) (minQ extQ rateQ slopeQ : Q) (bi bj : FineBin)
    (eI eJ : FineEnc) (feeQ : Q) (V W T : Bounds) (C : Interval.VWCached) : Nat → Bool
  | 0 =>
    if jump then (marketTestFastCached false extQ rateQ feeQ V W T C).1
    else (matrixLeafFastCached Q.zero rateQ feeQ V W T C).1
  | k + 1 =>
    let (ok, C1) :=
      if jump then marketTestFastCached false extQ rateQ feeQ V W T C
      else matrixLeafFastCached Q.zero rateQ feeQ V W T C
    if ok then true
    else
      let dV := Q.subRaw V.hi V.lo
      let dW := Q.subRaw W.hi W.lo
      let dT := Q.subRaw T.hi T.lo
      if Q.le (Q.max dV dW) (Q.mulRaw ⟨3, 1⟩ dT) then
        let tm := Q.mid T.lo T.hi
        fineRunFastAux jump minQ extQ rateQ slopeQ bi bj eI eJ feeQ V W ⟨T.lo, tm⟩ C1 k &&
        fineRunFastAux jump minQ extQ rateQ slopeQ bi bj eI eJ feeQ V W ⟨tm, T.hi⟩ C1 k
      else if Q.le dW dV then
        let vm := Q.mid V.lo V.hi
        let vl : Bounds := ⟨V.lo, vm⟩
        let vr : Bounds := ⟨vm, V.hi⟩
        let eIl := mkFineEnc bi vl
        let eIr := mkFineEnc bi vr
        fineRunFastAux jump minQ extQ rateQ slopeQ bi bj eIl eJ (fineFeeEnc jump minQ eIl eJ) vl W T
          (Interval.mkVWCached slopeQ vl W) k &&
        fineRunFastAux jump minQ extQ rateQ slopeQ bi bj eIr eJ (fineFeeEnc jump minQ eIr eJ) vr W T
          (Interval.mkVWCached slopeQ vr W) k
      else
        let wm := Q.mid W.lo W.hi
        let wl : Bounds := ⟨W.lo, wm⟩
        let wr : Bounds := ⟨wm, W.hi⟩
        let eJl := mkFineEnc bj wl
        let eJr := mkFineEnc bj wr
        fineRunFastAux jump minQ extQ rateQ slopeQ bi bj eI eJl (fineFeeEnc jump minQ eI eJl) V wl T
          (Interval.mkVWCached slopeQ V wl) k &&
        fineRunFastAux jump minQ extQ rateQ slopeQ bi bj eI eJr (fineFeeEnc jump minQ eI eJr) V wr T
          (Interval.mkVWCached slopeQ V wr) k

@[noinline] def fineRunFast (jump : Bool) (minQ extQ rateQ slopeQ : Q) (bi bj : FineBin)
    (V W T : Bounds) (k : Nat) : Bool :=
  let eI := mkFineEnc bi V
  let eJ := mkFineEnc bj W
  fineRunFastAux jump minQ extQ rateQ slopeQ bi bj eI eJ (fineFeeEnc jump minQ eI eJ) V W T
    (Interval.mkVWCached slopeQ V W) k

def fineRunFastAuxScaled (vwMul : Int) (jump : Bool) (minQ extQ rateQ slopeQ : Q) (bi bj : FineBin)
    (eI eJ : FineEnc) (feeQ : Q) (V W T : Bounds) (C : Interval.VWCached) : Nat → Bool
  | 0 =>
    if jump then (marketTestFastCached false extQ rateQ feeQ V W T C).1
    else (matrixLeafFastCached Q.zero rateQ feeQ V W T C).1
  | k + 1 =>
    let (ok, C1) :=
      if jump then marketTestFastCached false extQ rateQ feeQ V W T C
      else matrixLeafFastCached Q.zero rateQ feeQ V W T C
    if ok then true
    else
      let dV := Q.subRaw V.hi V.lo
      let dW := Q.subRaw W.hi W.lo
      let dT := Q.subRaw T.hi T.lo
      if Q.le (Q.mulRaw ⟨vwMul, 1⟩ (Q.max dV dW)) dT then
        let tm := Q.mid T.lo T.hi
        fineRunFastAuxScaled vwMul jump minQ extQ rateQ slopeQ bi bj eI eJ feeQ V W ⟨T.lo, tm⟩ C1 k &&
        fineRunFastAuxScaled vwMul jump minQ extQ rateQ slopeQ bi bj eI eJ feeQ V W ⟨tm, T.hi⟩ C1 k
      else if Q.le dW dV then
        let vm := Q.mid V.lo V.hi
        let vl : Bounds := ⟨V.lo, vm⟩
        let vr : Bounds := ⟨vm, V.hi⟩
        let eIl := mkFineEnc bi vl
        let eIr := mkFineEnc bi vr
        fineRunFastAuxScaled vwMul jump minQ extQ rateQ slopeQ bi bj eIl eJ (fineFeeEnc jump minQ eIl eJ) vl W T
          (Interval.mkVWCached slopeQ vl W) k &&
        fineRunFastAuxScaled vwMul jump minQ extQ rateQ slopeQ bi bj eIr eJ (fineFeeEnc jump minQ eIr eJ) vr W T
          (Interval.mkVWCached slopeQ vr W) k
      else
        let wm := Q.mid W.lo W.hi
        let wl : Bounds := ⟨W.lo, wm⟩
        let wr : Bounds := ⟨wm, W.hi⟩
        let eJl := mkFineEnc bj wl
        let eJr := mkFineEnc bj wr
        fineRunFastAuxScaled vwMul jump minQ extQ rateQ slopeQ bi bj eI eJl (fineFeeEnc jump minQ eI eJl) V wl T
          (Interval.mkVWCached slopeQ V wl) k &&
        fineRunFastAuxScaled vwMul jump minQ extQ rateQ slopeQ bi bj eI eJr (fineFeeEnc jump minQ eI eJr) V wr T
          (Interval.mkVWCached slopeQ V wr) k

@[noinline] def fineRunFastScaled (vwMul : Int) (jump : Bool) (minQ extQ rateQ slopeQ : Q) (bi bj : FineBin)
    (V W T : Bounds) (k : Nat) : Bool :=
  let eI := mkFineEnc bi V
  let eJ := mkFineEnc bj W
  fineRunFastAuxScaled vwMul jump minQ extQ rateQ slopeQ bi bj eI eJ (fineFeeEnc jump minQ eI eJ) V W T
    (Interval.mkVWCached slopeQ V W) k

end TrigFast

/-! ### 8b. Compiled `QuietEdge` / `QuietGrid` kernel (`QuietChecks`) -/

namespace Quiet

def chordQ : Q := Interval.chordQ
def hQ : Q := ⟨31, 100⟩
def etaQ : Q := ⟨16, 25⟩
def totalRateQ : Q := ⟨337, 25⟩
def rebateQ : Q := ⟨-53, 500⟩
def topQ : Q := ⟨1571, 1000⟩
def piHiQ : Q := Interval.piHi
def sqrtScale1e6 : Nat := 1000000
def qSqMinus1 : Q := Q.sub (Q.sq chordQ) Q.one
def inv2q : Q := Q.div Q.one (Q.mul ⟨2, 1⟩ chordQ)

def lowerRootFast (x : Q) : Q :=
  if x.num ≤ 0 then Q.zero
  else
    let whole := (x.num * ((sqrtScale1e6 * sqrtScale1e6 : Nat) : Int) / (x.den : Int)).toNat
    Q.mkNorm (Nat.sqrt whole : Int) sqrtScale1e6

def upperRootFast (x : Q) : Q :=
  if x.num ≤ 0 then Q.zero
  else
    let whole := (x.num * ((sqrtScale1e6 * sqrtScale1e6 : Nat) : Int) / (x.den : Int)).toNat
    Q.mkNorm ((Nat.sqrt whole + 1 : Nat) : Int) sqrtScale1e6

def minCosQ : Q := lowerRootFast (Q.sub Q.one (Q.div Q.one (Q.sq chordQ)))

@[inline] def sinLoPoly (x : Q) : Q :=
  let x2 := Q.sq x
  Q.mul x (Q.sub Q.one (Q.mul x2 (Q.sub ⟨1, 6⟩ (Q.mul x2 (Q.sub ⟨1, 120⟩ (Q.div x2 ⟨5040, 1⟩))))))

@[inline] def sinHiPoly (x : Q) : Q :=
  let x2 := Q.sq x
  Q.mul x (Q.sub Q.one (Q.mul x2 (Q.sub ⟨1, 6⟩ (Q.div x2 ⟨120, 1⟩))))

@[inline] def cosLoPoly (x : Q) : Q :=
  let x2 := Q.sq x
  Q.sub Q.one (Q.mul x2 (Q.sub ⟨1, 2⟩ (Q.mul x2 (Q.sub ⟨1, 24⟩ (Q.mul x2 (Q.sub ⟨1, 720⟩
    (Q.mul x2 (Q.sub ⟨1, 40320⟩ (Q.div x2 ⟨3628800, 1⟩)))))))))

@[inline] def cosHiPoly (x : Q) : Q :=
  let x2 := Q.sq x
  Q.sub Q.one (Q.mul x2 (Q.sub ⟨1, 2⟩ (Q.mul x2 (Q.sub ⟨1, 24⟩ (Q.mul x2 (Q.sub ⟨1, 720⟩
    (Q.mul x2 (Q.sub ⟨1, 40320⟩ (Q.mul x2 (Q.sub ⟨1, 3628800⟩ (Q.div x2 ⟨479001600, 1⟩)))))))))))

@[inline] def cosHi4 (x : Q) : Q :=
  let x2 := Q.sq x
  Q.add (Q.sub Q.one (Q.half x2)) (Q.div (Q.sq x2) ⟨24, 1⟩)

@[inline] def sinHiSigned (x : Q) : Q :=
  if Q.le Q.zero x then sinHiPoly x else Q.neg (sinLoPoly (Q.neg x))

/-- Unboxed `Int64` (`2^28`) conservative bracket check for `c ≤ cosLoPoly mid`. -/
@[inline] def cosLoGe28 (c mid : Q) : Int :=
  if mid.num < 0 || mid.den == 0 || mid.num > 2 * (mid.den : Int) then 0
  else
    let s : Int := (1 : Int) <<< 28
    let xd : Int := (mid.den : Int)
    let x2Lo : Int := (mid.num * mid.num * s) / (xd * xd)
    let x2Hi : Int := x2Lo + 1
    let aLo : Int := x2Lo / 3628800
    let aHi : Int := x2Hi / 3628800 + 1
    let bLo : Int := s / 40320 - aHi
    let bHi : Int := s / 40320 + 1 - aLo
    let cLo : Int := s / 720 - (if bHi < 0 then 0 else (bHi * x2Hi) / s + 1)
    let cHi : Int := s / 720 + 1 - (if bLo ≤ 0 then 0 else (bLo * x2Lo) / s)
    let dLo : Int := s / 24 - (if cHi < 0 then 0 else (cHi * x2Hi) / s + 1)
    let dHi : Int := s / 24 + 1 - (if cLo ≤ 0 then 0 else (cLo * x2Lo) / s)
    let eLo : Int := s / 2 - (if dHi < 0 then 0 else (dHi * x2Hi) / s + 1)
    let eHi : Int := s / 2 + 1 - (if dLo ≤ 0 then 0 else (dLo * x2Lo) / s)
    let vLo : Int := s - (if eHi < 0 then 0 else (eHi * x2Hi) / s + 1)
    let vHi : Int := s - (if eLo ≤ 0 then 0 else (eLo * x2Lo) / s)
    let cd : Int := (c.den : Int)
    if c.num * s ≤ vLo * cd then 1
    else if vHi * cd < c.num * s then -1
    else 0

def findCosGeLoop (c lo hi : Q) : Nat → Q × Q
  | 0 => (lo, cosLoPoly lo)
  | k + 1 =>
    let mid := Q.mid lo hi
    let goRight :=
      let h := cosLoGe28 c mid
      if h == 1 then true
      else if h == -1 then false
      else Q.le c (cosLoPoly mid)
    if goRight then findCosGeLoop c mid hi k else findCosGeLoop c lo mid k

def findCosLeLoop (c lo hi : Q) : Nat → Q × Q
  | 0 => (hi, cosHiPoly hi)
  | k + 1 =>
    let mid := Q.mid lo hi
    if Q.le (cosHiPoly mid) c then findCosLeLoop c lo mid k else findCosLeLoop c mid hi k

def findSinLoop (s lo hi : Q) : Nat → Q
  | 0 => if Q.le (sinHiSigned lo) s then lo else Q.neg topQ
  | k + 1 =>
    let mid := Q.mid lo hi
    if Q.le (sinHiSigned mid) s then findSinLoop s mid hi k else findSinLoop s lo mid k

def angleUpperFast (V : Bounds) : Q × Q :=
  let rlo := Q.div (Q.add (Q.sq V.lo) qSqMinus1) (Q.mul inv2q V.lo)
  let rhi := Q.div (Q.add (Q.sq V.hi) qSqMinus1) (Q.mul inv2q V.hi)
  -- `ratio t = (t*t + qSqMinus1) * inv2q / t`
  let _ := rlo; let _ := rhi
  let rat := fun t : Q => Q.div (Q.mul (Q.add (Q.sq t) qSqMinus1) inv2q) t
  let c :=
    if Q.le (Q.sq V.lo) qSqMinus1 && Q.le qSqMinus1 (Q.sq V.hi) then minCosQ
    else Q.min (rat V.lo) (rat V.hi)
  if Q.le Q.one c then (c, Q.zero)
  else
    let d := Q.sub Q.one c
    let u2 := Q.add (Q.add (Q.mul ⟨2, 1⟩ d) (Q.div (Q.sq d) ⟨3, 1⟩))
                    (Q.div (Q.mul (Q.sq d) d) ⟨10, 1⟩)
    let u := Q.add (upperRootFast u2) ⟨1, 1000000⟩
    (c, u)

def checkAngleFast (V : Bounds) (cu : Q × Q) : Bool :=
  let c := cu.1
  let u := cu.2
  let rc := Q.mul chordQ c
  let p := Q.max V.lo (Q.min V.hi rc)
  let slope := Q.sub (Q.mul ⟨2, 1⟩ p) (Q.mul ⟨2, 1⟩ rc)
  let c0 := Q.sub qSqMinus1 (Q.sq p)
  let tanLo := Q.add (Q.mul slope V.lo) c0
  let tanHi := Q.add (Q.mul slope V.hi) c0
  Q.lt Q.zero V.lo && Q.le Q.zero tanLo && Q.le Q.zero tanHi &&
    Q.le Q.zero u && Q.le u ⟨3, 1⟩ && Q.le (cosHi4 u) c

@[inline] def numFast (V W T : Bounds) : Q :=
  let g := Q.sub W.lo V.hi
  if Q.le g Q.zero then Q.mul g (cosHi4 (Q.half T.lo))
  else Q.mul g (Q.sub Q.one (Q.div (Q.sq T.hi) ⟨8, 1⟩))

@[inline] def sinFloorFast (V W T : Bounds) (dl du : Q) : Q :=
  let x := numFast V W T
  let a := if Q.le x Q.zero then dl else du
  if Q.lt Q.zero a then Q.div x a else ⟨-1, 1⟩

@[inline] def loss (z : Q) : Q :=
  let ht := Q.mul hQ topQ
  if Q.le z Q.zero then ht
  else
    let t1 := Q.div (Q.mul ⟨288, 529⟩ (Q.sq hQ)) z
    let t2 := Q.sub (Q.half hQ) (Q.mul ⟨11, 100⟩ z)
    let t3 := Q.add ht (Q.mul (Q.sub ⟨57, 800⟩ (Q.div (Q.mul ⟨29, 1⟩ topQ) ⟨80, 1⟩)) z)
    Q.min ht (Q.max t1 (Q.max t2 t3))

structure QCached where
  dl : Q
  du : Q
  dlSq : Q
  duSq : Q
  vwLo : Q
  vwHi : Q
  vwLo4 : Q
  vwHi4 : Q
  vwLoHalf : Q
  rowV : Q × Q
  okV : Bool
  rowW : Q × Q
  okW : Bool

def mkQCached (V W : Bounds) : QCached :=
  let rV := angleUpperFast V
  let rW := angleUpperFast W
  let dlv := Interval.dl V W
  let duv := Interval.du V W
  let vwLo := Q.mul V.lo W.lo
  let vwHi := Q.mul V.hi W.hi
  { dl := dlv
    du := duv
    dlSq := Q.sq dlv
    duSq := Q.sq duv
    vwLo := vwLo
    vwHi := vwHi
    vwLo4 := Q.mul ⟨4, 1⟩ vwLo
    vwHi4 := Q.mul ⟨4, 1⟩ vwHi
    vwLoHalf := Q.half vwLo
    rowV := rV
    okV := checkAngleFast V rV
    rowW := rW
    okW := checkAngleFast W rW }

def cellTestCoreFast (extra : Q) (l r : Bool) (rt slope rebTerm fee : Q)
    (V W T : Bounds) (C : QCached) : Bool :=
  if !(Q.le Q.zero V.lo && Q.le Q.zero W.lo && Q.le Q.zero T.lo && Q.le T.hi Q.one) then false
  else
    let okVW := C.okV && C.okW
    let u := Q.add (Q.add C.rowV.2 C.rowW.2) extra
    if Q.lt u T.lo && okVW then true
    else
      let T' : Bounds := if Q.lt u T.hi && okVW then ⟨T.lo, u⟩ else T
      let sL := Q.max Q.zero (sinLoPoly (Q.half T'.lo))
      let low := Q.add C.dlSq (Q.mul C.vwLo4 (Q.sq sL))
      if Q.lt ⟨4, 1⟩ low then true
      else
        let lsq := Q.max Q.zero low
        let sH := sinHiPoly (Q.half T'.hi)
        let zu := Q.add C.duSq (Q.mul C.vwHi4 (Q.sq sH))
        let hsq := Q.min ⟨4, 1⟩ zu
        let cu := upperRootFast hsq
        let cLo := lowerRootFast (Q.sub Q.one (Q.div4Raw hsq))
        let cHi := upperRootFast (Q.sub Q.one (Q.div4Raw lsq))
        let (aLo, cosALo) := if Q.le Q.one cHi then (Q.zero, Q.one) else findCosGeLoop cHi Q.zero topQ 17
        let (aHi, cosAHi) := if Q.le Q.one cLo then (Q.zero, Q.one) else findCosLeLoop cLo Q.zero topQ 17
        let lower := lowerRootFast lsq
        let skew :=
          if l == r then Q.zero
          else
            let bound := if l then sinFloorFast V W T' lower cu else sinFloorFast W V T' lower cu
            let af := findSinLoop bound ⟨-157, 100⟩ ⟨157, 100⟩ 16
            Q.sub (Q.mul hQ af) (loss low)
        let c1 := Q.add (Q.half (Q.mul cu (Q.add Q.one cHi))) (Q.mul rt aHi)
        let c2 := Q.add (Q.half (Q.mul cu (Q.sub Q.one cLo))) (Q.mul rt (Q.sub piHiQ aLo))
        let costVal := Q.max c1 c2
        let k := Q.sub C.vwLoHalf slope
        let lin := if Q.le Q.zero k then Q.mul k T'.lo else Q.mul k T'.hi
        let base := Q.add lin (Q.mul C.vwLoHalf (Q.sub (sinLoPoly T'.hi) T'.hi))
        Q.le fee (Q.add (Q.add (Q.sub base costVal) skew) rebTerm) &&
          (Q.le Q.zero cu && Q.le hsq (Q.sq cu) &&
           Q.le Q.zero cLo && Q.le cLo Q.one && Q.le Q.zero cHi &&
           Q.le (Q.sq cLo) (Q.sub Q.one (Q.div4Raw hsq)) &&
           Q.le (Q.sub Q.one (Q.div4Raw lsq)) (Q.sq cHi) &&
           Q.le Q.zero aLo && Q.le aLo ⟨3, 1⟩ &&
           Q.le Q.zero aHi && Q.le aHi ⟨3, 1⟩ &&
           (aLo == Q.zero || Q.le cHi cosALo) &&
           Q.le cosAHi cLo &&
           Q.le Q.zero lower && Q.le (Q.sq lower) lsq)

structure QuietBin where
  role : Bool
  node : Q
  ord : Array Q
  inc : Array Q
  maxInc : Q

@[inline] def mkQuietEnc (bin : QuietBin) (V : Bounds) : TrigFast.FineEnc :=
  let vShift : Bounds := ⟨Q.sub V.lo bin.node, Q.sub V.hi bin.node⟩
  let enc := fun k =>
    let o := bin.ord.getD k Q.zero
    let m := bin.inc.getD k Q.zero
    let sc := TrigFast.fineScaleBounds vShift m
    ⟨Q.add o sc.lo, Q.add o sc.hi⟩
  ⟨enc 0, enc 1, enc 2, enc 3, enc 4, enc 5, enc 6, enc 7⟩

def quietRunFastAux (jump : Bool) (minQ extQ rt slope rebTerm : Q) (bi bj : QuietBin)
    (eI eJ : TrigFast.FineEnc) (feeQ : Q) (V W T : Bounds) (C : QCached) : Nat → Bool
  | 0 => cellTestCoreFast extQ bi.role bj.role rt slope rebTerm feeQ V W T C
  | k + 1 =>
    if cellTestCoreFast extQ bi.role bj.role rt slope rebTerm feeQ V W T C then true
    else
      let wV := Q.mul bi.maxInc V.width
      let wW := Q.mul bj.maxInc W.width
      let wT := Q.mul ⟨3, 1⟩ T.width
      if Q.le (Q.max wV wW) wT then
        quietRunFastAux jump minQ extQ rt slope rebTerm bi bj eI eJ feeQ V W T.leftHalf C k &&
        quietRunFastAux jump minQ extQ rt slope rebTerm bi bj eI eJ feeQ V W T.rightHalf C k
      else if Q.le wW wV then
        let vl := V.leftHalf
        let vr := V.rightHalf
        let eIl := mkQuietEnc bi vl
        let eIr := mkQuietEnc bi vr
        quietRunFastAux jump minQ extQ rt slope rebTerm bi bj eIl eJ (TrigFast.fineFeeEnc jump minQ eIl eJ)
          vl W T (mkQCached vl W) k &&
        quietRunFastAux jump minQ extQ rt slope rebTerm bi bj eIr eJ (TrigFast.fineFeeEnc jump minQ eIr eJ)
          vr W T (mkQCached vr W) k
      else
        let wl := W.leftHalf
        let wr := W.rightHalf
        let eJl := mkQuietEnc bj wl
        let eJr := mkQuietEnc bj wr
        quietRunFastAux jump minQ extQ rt slope rebTerm bi bj eI eJl (TrigFast.fineFeeEnc jump minQ eI eJl)
          V wl T (mkQCached V wl) k &&
        quietRunFastAux jump minQ extQ rt slope rebTerm bi bj eI eJr (TrigFast.fineFeeEnc jump minQ eI eJr)
          V wr T (mkQCached V wr) k

@[noinline] def quietRunFast (jump : Bool) (minQ extQ rt slope rebTerm : Q) (bi bj : QuietBin)
    (V W T : Bounds) (k : Nat) : Bool :=
  let eI := mkQuietEnc bi V
  let eJ := mkQuietEnc bj W
  quietRunFastAux jump minQ extQ rt slope rebTerm bi bj eI eJ (TrigFast.fineFeeEnc jump minQ eI eJ)
    V W T (mkQCached V W) k

end Quiet

/-! ### 9. Compiled `Bridge.Census` population checker (`CensusAll`) -/

namespace Census

def walkNat (j : Nat) : Nat :=
  if j == 0 then 0 else if j == 1 then 9 else j - 2

def flipRunNat (j : Nat) : Nat :=
  (13 - j) % 11

def pow18 : Nat → Nat
  | 0 => 1
  | 1 => 18
  | 2 => 324
  | 3 => 5832
  | 4 => 104976
  | 5 => 1889568
  | 6 => 34012224
  | 7 => 612220032
  | 8 => 11019960576
  | 9 => 198359290368
  | 10 => 3570467226624
  | k => 18 ^ k

def wordKeyAux (g : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => wordKeyAux g k + g.getD k 0 * pow18 (10 - k)

def wordKey (g : Array Nat) : Nat := wordKeyAux g 11

def reflectedKeyAux (g : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => reflectedKeyAux g k + g.getD (flipRunNat k) 0 * pow18 (10 - k)

def reflectedKey (g : Array Nat) : Nat := reflectedKeyAux g 11

def addTri27 (adj : Array Nat) (a b c : Nat) : Array Nat :=
  let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  let adj := adj.set! a (adj.getD a 0 ||| m)
  let adj := adj.set! b (adj.getD b 0 ||| m)
  adj.set! c (adj.getD c 0 ||| m)

def addSideLoop (w : Nat) (s : Nat) : Nat → Array Nat → Array Nat
  | 0, adj => adj
  | k + 1, adj =>
    let adj := addSideLoop w s k adj
    let u := (s + k) % 17
    addTri27 adj w (10 + u) (10 + (u + 1) % 17)

def buildAdjSides (g : Array Nat) (j s : Nat) (adj : Array Nat) : Nat → Array Nat
  | 0 => adj
  | n + 1 =>
    let gj := g.getD j 0
    let adj := addSideLoop (walkNat j) s gj adj
    buildAdjSides g (j + 1) (s + gj) adj n

def buildAdjSwitches (g : Array Nat) (j s : Nat) (adj : Array Nat) : Nat → Array Nat
  | 0 => adj
  | n + 1 =>
    let gj := g.getD j 0
    let u := (s + gj) % 17
    let adj := addTri27 adj (walkNat j) (walkNat ((j + 1) % 11)) (10 + u)
    buildAdjSwitches g (j + 1) (s + gj) adj n

def buildAdj27 (g : Array Nat) : Array Nat :=
  let adj0 := Array.replicate 27 0
  let adj1 := buildAdjSides g 0 0 adj0 11
  buildAdjSwitches g 0 0 adj1 11

def binarySearch (routes : Array (Array Int)) (code : Nat) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | n + 1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      let i0 := 2 * m
      let v := (routes.getD (i0 / 2048) #[]).getD (i0 % 2048) 0
      if (code : Int) == v then
        let i1 := i0 + 1
        (routes.getD (i1 / 2048) #[]).getD (i1 % 2048) 0
      else if (code : Int) < v then binarySearch routes code n lo m
      else binarySearch routes code n (m + 1) hi
    else 0

def edge27 (adj : Array Nat) (x y : Nat) : Bool :=
  (adj.getD x 0).testBit y

def endOwner27 (adj : Array Nat) (x j : Nat) : Nat :=
  if edge27 adj x (10 + j) then j else (j + 16) % 17

def checkRejectLoop (edges : Array Int) (adj : Array Nat) (off w : Nat) (i : Nat) (acc : Int) : Bool :=
  if i < w then
    let ci := (edges.getD (off + i) 0).toNat
    let nextI := if i + 1 < w then i + 1 else 0
    let cnext := (edges.getD (off + nextI) 0).toNat
    let a := (ci / 112) % 17
    let b := (cnext / 112) % 17
    let n := ci % 112
    let wrapAB : Int := if b < a then 1000000000 else 0
    let wrapBA : Int := if a < b then 1000000000 else 0
    if n == 0 then
      if b == (a + 1) % 17 then
        checkRejectLoop edges adj off w (i + 1) (acc + (71150021 - wrapAB))
      else false
    else if n == 1 then
      if a == (b + 1) % 17 then
        checkRejectLoop edges adj off w (i + 1) (acc + wrapBA)
      else false
    else
      let wide := decide (12 ≤ n)
      let x := (if n < 12 then n - 2 else (n - 12) / 10) % 10
      let y := if n < 12 then x else (n - 12) % 10
      let ea := endOwner27 adj x a
      let eb := endOwner27 adj y b
      let lim : Int := if wide then 346987971 else 231569790
      let st : Int := (((b + 17 - a) % 17 : Nat) : Int)
      let ok :=
        edge27 adj x (10 + ea) && (ea == a || (ea + 1) % 17 == a) &&
        edge27 adj y (10 + eb) && (eb == b || (eb + 1) % 17 == b) &&
        (if wide then x != y && edge27 adj x y else x == y) &&
        decide (st * 71150021 < 1000000000 - lim)
      if ok then
        checkRejectLoop edges adj off w (i + 1) (acc + (lim - wrapAB))
      else false
  else decide (acc < 0)
termination_by w - i

def rejectWord (offsets edges : Array Int) (g : Array Nat) (k : Nat) : Bool :=
  let off := (offsets.getD k 0).toNat
  let off1 := (offsets.getD (k + 1) 0).toNat
  let w := off1 - off
  checkRejectLoop edges (buildAdj27 g) off w 0 0

def matchesRealKey (realKey : Nat) (g : Array Nat) : Bool :=
  Simplex.allRangeFrom 0 11 fun j =>
    g.getD j 0 == (realKey / pow18 (10 - j)) % 18

def checkWord (routes : Array (Array Int)) (offsets edges realIndex : Array Int) (g : Array Nat) : Bool :=
  let kg := wordKey g
  if kg ≤ reflectedKey g then
    let ref := binarySearch routes kg 18 0 106992
    if ref < 0 then
      rejectWord offsets edges g (-1 - ref).toNat
    else if 0 < ref && ref.toNat ≤ 8204 then
      let idx := ref.toNat - 1
      let rkey := (realIndex.getD (2 * idx) (-1)).toNat
      matchesRealKey rkey g
    else false
  else true

def ordinaryIndexNat (miss j : Nat) : Nat :=
  if j == 1 then 2 else if 3 ≤ j && j != miss + 3 then 1 else 0

def checkChoices (routes : Array (Array Int)) (offsets edges realIndex : Array Int)
    (miss : Nat) : Nat → Nat → Array Nat → Bool
  | 0, rem, g => if rem == 0 then checkWord routes offsets edges realIndex g else true
  | k + 1, rem, g =>
    let idx := 10 - k
    let base := ordinaryIndexNat miss idx
    if miss < 8 && idx == miss + 3 then
      checkChoices routes offsets edges realIndex miss k rem (g.set! idx base)
    else
      Simplex.allRangeFrom 0 (rem + 1) fun a =>
        checkChoices routes offsets edges realIndex miss k (rem - a) (g.set! idx (base + a))

/-- Compiled exact mirror of `BridgeLeaf.Trace.RunBook.Census.populationFast`. -/
@[noinline] def checkPopulation (routes : Array (Array Int))
    (offsets edges realIndex : Array Int) : Bool :=
  let g0 := Array.replicate 11 0
  checkChoices routes offsets edges realIndex 8 11 7 g0 &&
  Simplex.allRangeFrom 0 8 fun m =>
    checkChoices routes offsets edges realIndex m 11 8 g0

end Census

/-! ### 10. Compiled `EarScreen.closed`, `EarAddress.live`, and `AreaPlainAll` integer Cholesky PD -/

namespace EarExt

def expandMask32Aux (adj : Array UInt32) (m : UInt32) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | k + 1, acc =>
    let bit : UInt32 := (1 : UInt32) <<< k.toUInt32
    let acc' := if (m &&& bit) != 0 then acc ||| adj.getD k 0 else acc
    expandMask32Aux adj m k acc'

def expandMask32 (adj : Array UInt32) (m : UInt32) : UInt32 :=
  expandMask32Aux adj m 26 0

def buildAdj32 (w : Array Nat) : Array UInt32 :=
  (Ear.buildAdj w).map Nat.toUInt32

def bias64 : UInt64 := 1000000000000000
def twoBias64 : UInt64 := 2000000000000000
def top64 : UInt64 := 1000002000000000

def entryIJ64 (i j : Nat) (m0 m1 m2 m3 : UInt32) : UInt64 :=
  let wallIJ : UInt64 := if j < i then 1000000000 else 0
  let wallJI : UInt64 := if i < j then 1000000000 else 0
  let best : UInt64 := if i == j then bias64 else top64
  let best := if j == (i + 1) % 17 then min best (bias64 + 71150021 - wallIJ) else best
  let best := if i == (j + 1) % 17 then min best (bias64 + wallJI) else best
  let jMask : UInt32 := ((1 : UInt32) <<< j.toUInt32) ||| ((1 : UInt32) <<< ((j + 1) % 17).toUInt32)
  let st := (j + 17 - i) % 17
  let best := if st ≤ 13 && (m0 &&& jMask) != 0 then min best (bias64 + 71150021 - wallIJ) else best
  let best := if st ≤ 11 && (m1 &&& jMask) != 0 then min best (bias64 + 146300000 - wallIJ) else best
  let best := if st ≤ 10 && (m2 &&& jMask) != 0 then min best (bias64 + 231569790 - wallIJ) else best
  if st ≤ 9 && (m3 &&& jMask) != 0 then min best (bias64 + 346987971 - wallIJ) else best

def buildFlatRow64 (i : Nat) (m0 m1 m2 m3 : UInt32) (j : Nat) (M : Array UInt64) : Array UInt64 :=
  if j < 17 then
    buildFlatRow64 i m0 m1 m2 m3 (j + 1) (M.set! (i * 17 + j) (entryIJ64 i j m0 m1 m2 m3))
  else M
termination_by 17 - j

def buildFlatMatrix64Aux (adj : Array UInt32) (i : Nat) (M : Array UInt64) : Array UInt64 :=
  if i < 17 then
    let m0 : UInt32 := ((1 : UInt32) <<< i.toUInt32) ||| ((1 : UInt32) <<< ((i + 1) % 17).toUInt32)
    let m1 := expandMask32 adj m0
    let m2 := expandMask32 adj m1
    let m3 := expandMask32 adj m2
    buildFlatMatrix64Aux adj (i + 1) (buildFlatRow64 i m0 m1 m2 m3 0 M)
  else M
termination_by 17 - i

def buildFlatMatrix64 (adj : Array UInt32) : Array UInt64 :=
  buildFlatMatrix64Aux adj 0 (Array.replicate 289 top64)

def checkTwoCycles64 (M : Array UInt64) : Bool :=
  Simplex.allRangeFrom 0 17 fun i =>
    Simplex.allRangeFrom (i + 1) (16 - i) fun j =>
      twoBias64 ≤ M.getD (i * 17 + j) top64 + M.getD (j * 17 + i) top64

def relaxFlatInner64 (M : Array UInt64) (kBase iBase : Nat) (mik : UInt64) (j : Nat) : Array UInt64 :=
  if j < 17 then
    let mkj := M.getD (kBase + j) top64
    let sum := mik + mkj - bias64
    let idx := iBase + j
    let M := if sum < M.getD idx top64 then M.set! idx sum else M
    relaxFlatInner64 M kBase iBase mik (j + 1)
  else M
termination_by 17 - j

def relaxFlatOuter64 (M : Array UInt64) (k kBase i iBase : Nat) : Option (Array UInt64) :=
  if i < 17 then
    if i == k then relaxFlatOuter64 M k kBase (i + 1) (iBase + 17)
    else
      let mik := M.getD (iBase + k) top64
      let mki := M.getD (kBase + i) top64
      if mik + mki < twoBias64 then none
      else
        let M := relaxFlatInner64 M kBase iBase mik 0
        relaxFlatOuter64 M k kBase (i + 1) (iBase + 17)
  else some M
termination_by 17 - i

def checkCloseFlat64 (M : Array UInt64) (k kBase : Nat) : Bool :=
  if k < 17 then
    if M.getD (kBase + k) top64 < bias64 then false
    else
      match relaxFlatOuter64 M k kBase 0 0 with
      | none => false
      | some M' => checkCloseFlat64 M' (k + 1) (kBase + 17)
  else
    Simplex.allRangeFrom 0 17 fun i => bias64 ≤ M.getD (i * 17 + i) top64
termination_by 17 - k

/-- Zero-GMP `UInt32` bitmask + `UInt64` flat-array mirror of `Ear.screenCheck`. -/
@[noinline] def screenCheckFast (w : Array Nat) : Bool :=
  let M := buildFlatMatrix64 (buildAdj32 w)
  if !checkTwoCycles64 M then false
  else checkCloseFlat64 M 0 0

def closeMatrixAux (M : Array (Array Int)) (k : Nat) : Array (Array Int) :=
  if k < 17 then closeMatrixAux (Ear.relaxStep M k) (k + 1)
  else M
termination_by 17 - k

/-- Compiled exact mirror of `EarRing.Screen.closed` taking `w : Array Nat` of length 17. -/
@[noinline] def screenClosed (w : Array Nat) : Array (Array Int) :=
  closeMatrixAux (Ear.buildMatrix (Ear.buildAdj w)) 0

def wordKey17Aux (w : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => wordKey17Aux w k + w.getD k 0 * (1 <<< (2 * (16 - k)))

def wordKey17 (w : Array Nat) : Nat := wordKey17Aux w 17

def reflWordKey17Aux (s : Nat) (w : Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => reflWordKey17Aux s w k + w.getD ((s + 17 - k) % 17) 0 * (1 <<< (2 * (16 - k)))

def reflWordKey17 (s : Nat) (w : Array Nat) : Nat := reflWordKey17Aux s w 17

def alphabet17 (s i : Nat) : List Nat :=
  if i == 0 || (s != 0 && i == s) then [0] else [1, 2, 3]

def token17 (a : Nat) : Nat :=
  if a == 3 then 1 else 0

def fillLiveAux (s : Nat) : Nat → Nat → Nat → Array Nat → Array (List Nat) → Array (List Nat)
  | 0, m, _, cur, acc =>
    if m == 0 then
      if wordKey17 cur ≤ reflWordKey17 s cur && screenCheckFast cur then
        acc.push cur.toList
      else acc
    else acc
  | k + 1, m, d, cur, acc =>
    let idx := 16 - k
    (alphabet17 s idx).foldl (fun acc a =>
      let tok := token17 a
      if a - 1 ≤ m && tok ≤ d && m - (a - 1) ≤ k + (d - tok) then
        fillLiveAux s k (m - (a - 1)) (d - tok) (cur.set! idx a) acc
      else acc) acc

/-- Compiled exact mirror of `EarRing.Index.live s` for `s : Fin 9`. -/
@[noinline] def liveWords (s : Nat) : List (List Nat) :=
  (fillLiveAux s 17 9 1 (Array.replicate 17 0) #[]).toList

end EarExt

namespace MatrixExt

def lcmDenFlatAux (terms : Array (Int × Nat × Nat × Nat × Nat)) (i : Nat) (acc : Nat) : Nat :=
  if i < terms.size then
    let d := (terms.getD i (0, 1, 0, 0, 0)).2.1
    lcmDenFlatAux terms (i + 1) (Nat.lcm d acc)
  else acc
termination_by terms.size - i

def addEntryM (M : Array (Array Int)) (r c : Nat) (d : Int) : Array (Array Int) :=
  let row := M.getD r #[]
  M.set! r (row.set! c (row.getD c 0 + d))

def addAtomM (v : Nat) (M : Array (Array Int)) (k : Int) (tag a b : Nat) : Array (Array Int) :=
  let ax := a; let ay := v + a
  let bx := b; let by_ := v + b
  if tag == 0 then
    let k2 := 2 * k
    let M := addEntryM M ax ax k2
    let M := addEntryM M bx bx k2
    let M := addEntryM M ax bx (-k2)
    let M := addEntryM M bx ax (-k2)
    let M := addEntryM M ay ay k2
    let M := addEntryM M by_ by_ k2
    let M := addEntryM M ay by_ (-k2)
    addEntryM M by_ ay (-k2)
  else if tag == 1 then
    let M := addEntryM M ax bx k
    let M := addEntryM M bx ax k
    let M := addEntryM M ay by_ k
    addEntryM M by_ ay k
  else
    let M := addEntryM M ax by_ k
    let M := addEntryM M by_ ax k
    let M := addEntryM M ay bx (-k)
    addEntryM M bx ay (-k)

def buildIntMatrixFlatLoop (v den : Nat) (terms : Array (Int × Nat × Nat × Nat × Nat))
    (i : Nat) (M : Array (Array Int)) : Array (Array Int) :=
  if i < terms.size then
    let (num, d, tag, a, b) := terms.getD i (0, 1, 0, 0, 0)
    let sc : Int := num * ((den / d : Nat) : Int)
    buildIntMatrixFlatLoop v den terms (i + 1) (addAtomM v M sc tag a b)
  else M
termination_by terms.size - i

/-- Compiled exact mirror of `AreaPlainAll.buildIntMatrixF` on flattened `(num, den, tag, a, b)` terms. -/
@[noinline] def buildIntMatrixFlat (v : Nat) (terms : Array (Int × Nat × Nat × Nat × Nat)) :
    Int × Array (Array Int) :=
  let den := lcmDenFlatAux terms 0 1
  let zero := Array.replicate (v + v) (Array.replicate (v + v) 0)
  (2 * (den : Int), buildIntMatrixFlatLoop v den terms 0 zero)

def divRoundInt (num den : Int) : Int :=
  if num ≥ 0 then (num + den / 2) / den else -((-num + den / 2) / den)

/-- Compiled untrusted integer Cholesky factor proposer matching `AreaPlainAll.tryCholF`. -/
@[noinline] def tryCholInt (n : Nat) (S eps : Int) (B : Array (Array Int)) : Option (Array (Array Int)) := Id.run do
  let S2 : Int := S * S
  let mut C : Array (Array Int) := Array.replicate n (Array.replicate n 0)
  for j in [0:n] do
    let bj := B.getD j #[]
    let cj := C.getD j #[]
    let mut diag : Int := S2 * bj.getD j 0 - eps
    for k in [0:j] do
      let cjk := cj.getD k 0
      if cjk != 0 then diag := diag - cjk * cjk
    if diag ≤ 0 then return none
    let d : Int := (Nat.sqrt diag.toNat : Int)
    if d ≤ 0 then return none
    C := C.set! j (cj.set! j d)
    let cj := C.getD j #[]
    for i in [j+1:n] do
      let ci := C.getD i #[]
      let mut s : Int := S2 * (B.getD i #[]).getD j 0
      for k in [0:j] do
        let cik := ci.getD k 0
        let cjk := cj.getD k 0
        if cik != 0 && cjk != 0 then s := s - cik * cjk
      if s != 0 then
        C := C.set! i (ci.set! j (divRoundInt s d))
  return some C

/-- Compiled loop calling `tryCholInt` + `certifyIntPDLower` matching `AreaPlainAll.pdLoopF`. -/
def dotLowerAux (ci cj : Array Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let cik := ci.getD k 0
    let acc' := if cik == 0 then acc else acc + cik * cj.getD k 0
    dotLowerAux ci cj k acc'

/-- Lower-triangular sparse mirror of `Matrix.certifyIntPD` on `lowerTri n C`. -/
@[noinline] def certifyIntPDLower (n : Nat) (S : Int) (B C : Array (Array Int)) : Bool :=
  let S2 : Int := S * S
  Simplex.allRangeFrom 0 n (fun i =>
    let bi := B.getD i #[]
    Simplex.allRangeFrom 0 i fun j =>
      bi.getD j 0 == (B.getD j #[]).getD i 0) &&
  Simplex.allRangeFrom 0 n fun i =>
    let bi := B.getD i #[]
    let ci := C.getD i #[]
    let eii := S2 * bi.getD i 0 - dotLowerAux ci ci (i + 1) 0
    let offSum := Matrix.sumIntRange n (fun j =>
      if j == i then 0
      else
        let cj := C.getD j #[]
        let m := if i ≤ j then i + 1 else j + 1
        let eij := S2 * bi.getD j 0 - dotLowerAux ci cj m 0
        Int.ofNat eij.natAbs)
    decide (offSum < eii)

@[noinline] def pdLoopInt (n : Nat) (S : Int) (B : Array (Array Int)) : Nat → Int → Bool
  | 0, _ => false
  | k + 1, eps =>
    if eps ≤ 0 then false else
    match tryCholInt n S eps B with
    | some C => certifyIntPDLower n S B C
    | none => pdLoopInt n S B k (eps / 8)

def minDiagInt (n : Nat) (B : Array (Array Int)) : Int := Id.run do
  let mut m : Int := (B.getD 0 #[]).getD 0 0
  for i in [1:n] do
    let v := (B.getD i #[]).getD i 0
    if v < m then m := v
  return m

/-- Compiled 3-schedule integer Cholesky + Gershgorin PD checker matching `AreaPlainAll.pdFastN`. -/
@[noinline] def pdFastInt (n : Nat) (qden : Int) (B : Array (Array Int)) : Bool :=
  let md := max qden (minDiagInt n B)
  if pdLoopInt n 1000000 B 18 (1000000 * 1000000 * md / 100000) then true
  else if pdLoopInt n 1024 B 18 (1024 * 1024 * md / 1000) then true
  else pdLoopInt n 1000000000000 B 25 (1000000000000 * 1000000000000 * md / 100000)

end MatrixExt

/-! ### 11. Compiled turn-unit trigonometric bounds (`AreaPhase`, `EarTightWindow`) -/

namespace TrigExt

def twoPiNum : Int := 628318530717958647693
def twoPiDen : Nat := 100000000000000000000

/-- Exact unreduced `(sum, den)` for `sinTaylor (2 * piApprox * u)` / `cosTaylor (2 * piApprox * u)`. -/
@[noinline] def turnTaylorFrac (sine : Bool) (uNum : Int) (uDen : Nat) : Int × Int :=
  let rawN : Int := twoPiNum * uNum
  let rawD : Nat := twoPiDen * uDen
  let g := Nat.gcd rawN.natAbs rawD
  let xN : Int := if g ≤ 1 then rawN else rawN / (g : Int)
  let xD : Nat := if g ≤ 1 then rawD else rawD / g
  let (_, s, d) := Trig.integerTaylor sine xN xD 24
  (s, d)

/-- Zero-GCD exact integer mirror of `RationalTrig.checkSinTurn` / `checkCosTurn`. -/
@[noinline] def checkTurnInt (sine : Bool) (uNum : Int) (uDen : Nat)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) : Bool :=
  if 0 ≤ uNum && uNum ≤ (uDen : Int) then
    let (s, d) := turnTaylorFrac sine uNum uDen
    let eNum : Int := 10 * uNum + (uDen : Int)
    let eDen : Int := Trig.radianErrDen * (uDen : Int)
    let sE : Int := s * eDen
    let dE : Int := d * eNum
    let denE : Int := d * eDen
    decide (loNum * denE ≤ (sE - dE) * (loDen : Int) ∧
            (sE + dE) * (hiDen : Int) ≤ hiNum * denE)
  else false

def millionInt : Int := 1000000
def precInt : Int := 1000000000000

/-- Exact integer `⌊10^6 * (s / d) + 1/2⌋` for `d > 0`. -/
def nearestMillion (s d : Int) : Int :=
  Int.ediv (2 * millionInt * s + d) (2 * d)

/-- Exact integer `-(⌊-10^12 * max(|v/10^6 - (sE - dE)/denE|, |v/10^6 - (sE + dE)/denE|)⌋)` for `denE > 0`. -/
def dxPrec12 (v sE dE denE : Int) : Int :=
  let a1 : Int := v * denE - millionInt * (sE - dE)
  let a2 : Int := v * denE - millionInt * (sE + dE)
  let m : Int := max (Int.ofNat a1.natAbs) (Int.ofNat a2.natAbs)
  0 - Int.ediv (0 - millionInt * m) denE

/-- Compiled exact mirror of `EarRing.Area.Tight.angle` returning `(c, s, cosErrNum12, sinErrNum12, cosWidthNum12)`. -/
@[noinline] def tightAngleData (lNum : Int) (lDen : Nat) (hNum : Int) (hDen : Nat) :
    Int × Int × Int × Int × Int :=
  let tNum : Int := lNum * (hDen : Int) + hNum * (lDen : Int)
  let wNum : Int := hNum * (lDen : Int) - lNum * (hDen : Int)
  let twDen : Nat := 2 * lDen * hDen
  let gt := Nat.gcd tNum.natAbs twDen
  let tN : Int := if gt ≤ 1 then tNum else tNum / (gt : Int)
  let tD : Nat := if gt ≤ 1 then twDen else twDen / gt
  let (cs, cd) := turnTaylorFrac false tN tD
  let (ss, sd) := turnTaylorFrac true tN tD
  let c := nearestMillion cs cd
  let s := nearestMillion ss sd
  let teNum : Int := 10 * tN + (tD : Int)
  let teDen : Int := Trig.radianErrDen * (tD : Int)
  let cosErr := dxPrec12 c (cs * teDen) (cd * teNum) (cd * teDen)
  let sinErr := dxPrec12 s (ss * teDen) (sd * teNum) (sd * teDen)
  let gw := Nat.gcd wNum.natAbs twDen
  let wN : Int := if gw ≤ 1 then wNum else wNum / (gw : Int)
  let wD : Nat := if gw ≤ 1 then twDen else twDen / gw
  let (ws, wd) := turnTaylorFrac false wN wD
  let weNum : Int := 10 * wN + (wD : Int)
  let weDen : Int := Trig.radianErrDen * (wD : Int)
  let cosWidth := Int.ediv (precInt * (ws * weDen - wd * weNum)) (wd * weDen)
  (c, s, cosErr, sinErr, cosWidth)

end TrigExt

/-! ### 12. Compiled flat-array `EarPure` 52-pivot Schur & sweep-line `checkSym3` (`EarAll`) -/

namespace EarPureExt

def schurZeroRowLoop (n : Nat) (pBase : Nat) (j : Nat) (flat : Array Int) : Array Int :=
  if j < n then
    schurZeroRowLoop n pBase (j + 1) (flat.set! (pBase + j) 0)
  else flat
termination_by n - j

def collectNzColsLoop (n p pBase j : Nat) (flat : Array Int) (acc : Array (Nat × Int)) : Array (Nat × Int) :=
  if j < n then
    let acc' :=
      if j == p then acc
      else
        let other := flat.getD (pBase + j) 0
        if other == 0 then acc else acc.push (j, other)
    collectNzColsLoop n p pBase (j + 1) flat acc'
  else acc
termination_by n - j

def schurNzColsLoop (i iBase : Nat) (weight den : Int) (nz : Array (Nat × Int)) (k : Nat) (flat : Array Int) : Array Int :=
  if k < nz.size then
    let pair := nz.getD k (0, 0)
    let j := pair.1
    let flat' :=
      if j == i then flat
      else
        let idx := iBase + j
        flat.set! idx (flat.getD idx 0 + weight * pair.2 / den)
    schurNzColsLoop i iBase weight den nz (k + 1) flat'
  else flat
termination_by nz.size - k

def schurRowLoop (n : Nat) (p pBase : Nat) (den : Int) (nz : Array (Nat × Int)) (i iBase : Nat) (flat : Array Int) : Array Int :=
  if i < n then
    let flat' :=
      if i == p then flat
      else
        let weight := flat.getD (iBase + p) 0
        if weight == 0 then
          if flat.getD (iBase + i) 0 == 0 then flat
          else flat.set! (iBase + i) 0
        else
          let flat1 := flat.set! (iBase + p) 0
          let flat2 := if flat1.getD (iBase + i) 0 == 0 then flat1 else flat1.set! (iBase + i) 0
          schurNzColsLoop i iBase weight den nz 0 flat2
    schurRowLoop n p pBase den nz (i + 1) (iBase + n) flat'
  else schurZeroRowLoop n pBase 0 flat
termination_by n - i

def schurRowTotalAux (flat : Array Int) (pBase : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => schurRowTotalAux flat pBase k + flat.getD (pBase + k) 0

@[noinline] def schurRunFlatLoop (n : Nat) : List Nat → Array Int → Option (Array Int)
  | [], flat => some flat
  | p :: ps, flat =>
    if p < n then
      let pBase := p * n
      let den := schurRowTotalAux flat pBase n
      if 0 < den then
        let nz := collectNzColsLoop n p pBase 0 flat (Array.mkEmpty n)
        let flat' := schurRowLoop n p pBase den nz 0 0 flat
        schurRunFlatLoop n ps flat'
      else none
    else none

def flattenTableAux (n : Nat) (t : Array (Array Int)) (i : Nat) (acc : Array Int) : Array Int :=
  if i < n then
    let row := t.getD i #[]
    let rec pushRow (j : Nat) (a : Array Int) : Array Int :=
      if j < n then pushRow (j + 1) (a.push (row.getD j 0)) else a
    termination_by n - j
    flattenTableAux n t (i + 1) (pushRow 0 acc)
  else acc
termination_by n - i

def unflattenTable (n : Nat) (flat : Array Int) : Array (Array Int) :=
  Array.ofFn fun i : Fin n =>
    Array.ofFn fun j : Fin n =>
      flat.getD (i.val * n + j.val) 0

@[noinline] def runLocalFlat (n : Nat) (ps : List Nat) (t : Array (Array Int)) : Option (Array (Array Int)) :=
  match schurRunFlatLoop n ps (flattenTableAux n t 0 (Array.mkEmpty (n * n))) with
  | none => none
  | some flat => some (unflattenTable n flat)

def collectSymNzLoop (n p pBase j : Nat) (flat : Array Int)
    (nz : Array (Nat × Int)) (den : Int) : Array (Nat × Int) × Int :=
  if j < n then
    if j == p then collectSymNzLoop n p pBase (j + 1) flat nz den
    else
      let v := flat.getD (pBase + j) 0
      if v == 0 then collectSymNzLoop n p pBase (j + 1) flat nz den
      else collectSymNzLoop n p pBase (j + 1) flat (nz.push (j, v)) (den + v)
  else (nz, den)
termination_by n - j

def zeroSymPivotLoop (n p pBase : Nat) (nz : Array (Nat × Int)) (k : Nat) (flat : Array Int) : Array Int :=
  if k < nz.size then
    let j := (nz.getD k (0, 0)).1
    let flat1 := flat.set! (pBase + j) 0
    let flat2 := flat1.set! (j * n + p) 0
    zeroSymPivotLoop n p pBase nz (k + 1) flat2
  else flat
termination_by nz.size - k

def schurSymInnerLoop (n : Nat) (den : Int) (nz : Array (Nat × Int)) (ia : Nat) (wa : Int) (b : Nat) (flat : Array Int) : Array Int :=
  if b < nz.size then
    let pb := nz.getD b (0, 0)
    let ib := pb.1
    let idx1 := ia * n + ib
    let idx2 := ib * n + ia
    let newVal := flat.getD idx1 0 + wa * pb.2 / den
    let flat1 := flat.set! idx1 newVal
    let flat2 := flat1.set! idx2 newVal
    schurSymInnerLoop n den nz ia wa (b + 1) flat2
  else flat
termination_by nz.size - b

def schurSymOuterLoop (n : Nat) (den : Int) (nz : Array (Nat × Int)) (a : Nat) (flat : Array Int) : Array Int :=
  if a + 1 < nz.size then
    let pa := nz.getD a (0, 0)
    let flat' := schurSymInnerLoop n den nz pa.1 pa.2 (a + 1) flat
    schurSymOuterLoop n den nz (a + 1) flat'
  else flat
termination_by nz.size - a

@[noinline] def schurSymRunFlatLoop (n : Nat) : List Nat → Array Int → Option (Array Int)
  | [], flat => some flat
  | p :: ps, flat =>
    if p < n then
      let pBase := p * n
      let (nz, den) := collectSymNzLoop n p pBase 0 flat (Array.mkEmpty n) 0
      if 0 < den then
        let flat1 := schurSymOuterLoop n den nz 0 flat
        let flat2 := zeroSymPivotLoop n p pBase nz 0 flat1
        schurSymRunFlatLoop n ps flat2
      else none
    else none

/-- Fast symmetric zero-diagonal `runLocal` using `O(k^2 / 2)` unordered pair updates. -/
@[noinline] def runSymFlat (n : Nat) (ps : List Nat) (t : Array (Array Int)) : Option (Array (Array Int)) :=
  match schurSymRunFlatLoop n ps (flattenTableAux n t 0 (Array.mkEmpty (n * n))) with
  | none => none
  | some flat => some (unflattenTable n flat)

def addDiffPair (diffs : Array Int) (i j' : Nat) (inc : Int) : Array Int :=
  if inc == 0 then diffs
  else
    let d1 := diffs.set! i (diffs.getD i 0 + inc)
    d1.set! j' (d1.getD j' 0 - inc)

def buildStartsEndsLoop {α : Type} (n : Nat) (entries : Array α) (getIJ : α → Nat × Nat)
    (k : Nat) (starts ends : Array (Array Nat)) : Array (Array Nat) × Array (Array Nat) :=
  if h : k < entries.size then
    let (i, j) := getIJ entries[k]
    let starts' :=
      if i < j && i < n then starts.set! i ((starts.getD i #[]).push k) else starts
    let ends' :=
      if i < j && j < n then ends.set! j ((ends.getD j #[]).push k) else ends
    buildStartsEndsLoop n entries getIJ (k + 1) starts' ends'
  else (starts, ends)
termination_by entries.size - k

def checkPrefSweepLoop (n minV : Nat) (base thresh : Int) (diffs : Array Int) (v : Nat) (pref : Int) : Bool :=
  if v < n then
    let pref' := pref + diffs.getD v 0
    if minV ≤ v && base + pref' < thresh then false
    else checkPrefSweepLoop n minV base thresh diffs (v + 1) pref'
  else true
termination_by n - v

def initSym2Loop (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int))
    (k : Nat) (base : Int) (diffs : Array Int) : Int × Array Int :=
  if h : k < entries.size then
    let (i, j, v0, v1, _) := entries[k]
    let base' := base + v0
    let diffs' :=
      if i < j && i < n then addDiffPair diffs i (min j n) (v1 - v0) else diffs
    initSym2Loop n entries (k + 1) base' diffs'
  else (base, diffs)
termination_by entries.size - k

def applyBucket2Loop (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int))
    (bucket : Array Nat) (sign : Int) (idx : Nat) (base : Int) (diffs : Array Int) : Int × Array Int :=
  if h : idx < bucket.size then
    let k := bucket[idx]
    let (i, j, v0, v1, v2) := entries.getD k (0, 0, 0, 0, 0)
    let d0 := v1 - v0
    let d1 := v2 - v1
    let dinc := sign * (d1 - d0)
    let base' := base + sign * d0
    let diffs' := addDiffPair diffs i (min j n) dinc
    applyBucket2Loop n entries bucket sign (idx + 1) base' diffs'
  else (base, diffs)
termination_by bucket.size - idx

def sweepSym2ULoop (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int))
    (starts ends : Array (Array Nat)) (thresh : Int) (u : Nat) (base : Int) (diffs : Array Int) : Bool :=
  if u < n then
    let (b1, d1) := applyBucket2Loop n entries (starts.getD u #[]) 1 0 base diffs
    let (b2, d2) := applyBucket2Loop n entries (ends.getD u #[]) (-1) 0 b1 d1
    if checkPrefSweepLoop n u b2 thresh d2 0 0 then
      sweepSym2ULoop n entries starts ends thresh (u + 1) b2 d2
    else false
  else true
termination_by n - u

/-- Bucketed 2D sweep-line exact mirror of `Simplex.checkSymInt2` in `O(m + n^2)`. -/
@[noinline] def checkSymInt2Sweep2 (n : Nat)
    (entries : Array (Nat × Nat × Int × Int × Int)) (thresh : Int) : Bool :=
  let (starts, ends) := buildStartsEndsLoop n entries (fun e => (e.1, e.2.1)) 0
    (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])
  let (base0, diffs0) := initSym2Loop n entries 0 0 (Array.replicate (n + 1) 0)
  sweepSym2ULoop n entries starts ends thresh 0 base0 diffs0

def initSym3Loop (n u : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int))
    (k : Nat) (base : Int) (diffs : Array Int) : Int × Array Int :=
  if h : k < entries.size then
    let (i, j, v0, v1, v2, _) := entries[k]
    let cu := i ≤ u && u < j
    let val : Int := if cu then v1 else v0
    let nxt : Int := if cu then v2 else v1
    let base' := base + val
    let diffs' :=
      if i < j && i < n then addDiffPair diffs i (min j n) (nxt - val) else diffs
    initSym3Loop n u entries (k + 1) base' diffs'
  else (base, diffs)
termination_by entries.size - k

def applyBucket3Loop (n u : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int))
    (bucket : Array Nat) (sign : Int) (idx : Nat) (base : Int) (diffs : Array Int) : Int × Array Int :=
  if h : idx < bucket.size then
    let k := bucket[idx]
    let (i, j, v0, v1, v2, v3) := entries.getD k (0, 0, 0, 0, 0, 0)
    let cu := i ≤ u && u < j
    let a0 : Int := if cu then v1 else v0
    let a1 : Int := if cu then v2 else v1
    let a2 : Int := if cu then v3 else v2
    let d0 := a1 - a0
    let d1 := a2 - a1
    let dinc := sign * (d1 - d0)
    let base' := base + sign * d0
    let diffs' := addDiffPair diffs i (min j n) dinc
    applyBucket3Loop n u entries bucket sign (idx + 1) base' diffs'
  else (base, diffs)
termination_by bucket.size - idx

def sweepSym3VLoop (n u : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int))
    (starts ends : Array (Array Nat)) (thresh : Int) (v : Nat) (base : Int) (diffs : Array Int) : Bool :=
  if v < n then
    let (b1, d1) := applyBucket3Loop n u entries (starts.getD v #[]) 1 0 base diffs
    let (b2, d2) := applyBucket3Loop n u entries (ends.getD v #[]) (-1) 0 b1 d1
    let ok := if u ≤ v then checkPrefSweepLoop n v b2 thresh d2 0 0 else true
    if ok then sweepSym3VLoop n u entries starts ends thresh (v + 1) b2 d2 else false
  else true
termination_by n - v

def sweepSym3ULoop (n : Nat) (entries : Array (Nat × Nat × Int × Int × Int × Int))
    (starts ends : Array (Array Nat)) (thresh : Int) (u : Nat) : Bool :=
  if u < n then
    let (base0, diffs0) := initSym3Loop n u entries 0 0 (Array.replicate (n + 1) 0)
    if sweepSym3VLoop n u entries starts ends thresh 0 base0 diffs0 then
      sweepSym3ULoop n entries starts ends thresh (u + 1)
    else false
  else true
termination_by n - u

/-- Bucketed `(u, v)` sweep-line exact mirror of `Simplex.checkSymInt3`. -/
@[noinline] def checkSymInt3Sweep (n : Nat)
    (entries : Array (Nat × Nat × Int × Int × Int × Int)) (thresh : Int) : Bool :=
  let (starts, ends) := buildStartsEndsLoop n entries (fun e => (e.1, e.2.1)) 0
    (Array.replicate (n + 1) #[]) (Array.replicate (n + 1) #[])
  sweepSym3ULoop n entries starts ends thresh 0

def addFlatSym (n : Nat) (flat : Array Int) (a b : Nat) (inc : Int) : Array Int :=
  let curAB := flat.getD (a * n + b) 0
  let flat := flat.set! (a * n + b) (curAB + inc)
  let curBA := flat.getD (b * n + a) 0
  flat.set! (b * n + a) (curBA + inc)

def buildInputFlatLoop1 (tbl : Array (Nat × Nat × Nat)) (v : Array Int) (scale : Int)
    (e : Nat) (flat : Array Int) : Array Int :=
  if e < 78 then
    let w := (v.getD e 0).toNat
    if w == 0 then
      buildInputFlatLoop1 tbl v scale (e + 1) flat
    else
      let j := e / 3
      let k := e % 3
      let (t0, t1, t2) := tbl.getD j (0, 0, 0)
      let c := if k == 0 then t0 else if k == 1 then t1 else t2
      let a := 17 + c
      let b := 43 + j
      let flat := addFlatSym 69 flat a b ((w : Int) * scale)
      buildInputFlatLoop1 tbl v scale (e + 1) flat
  else flat
termination_by 78 - e

def buildInputFlatLoop2 (v : Array Int) (scale : Int) (s : Nat) (flat : Array Int) : Array Int :=
  if h : s < 34 then
    let e := 78 + s
    let w := (v.getD e 0).toNat
    if w == 0 then
      buildInputFlatLoop2 v scale (s + 1) flat
    else
      let half := s / 2
      let near := if s % 2 == 0 then half else (half + 1) % 17
      let a := 26 + near
      let b := half
      let flat := addFlatSym 69 flat a b ((w : Int) * scale)
      buildInputFlatLoop2 v scale (s + 1) flat
  else flat
termination_by 34 - s

def buildInputFlat (tbl : Array (Nat × Nat × Nat)) (v : Array Int) : Array Int :=
  let scale : Int := 18446744073709551616
  let flat := Array.replicate (69 * 69) 0
  let flat := buildInputFlatLoop1 tbl v scale 0 flat
  buildInputFlatLoop2 v scale 0 flat

def runSymFlatDirect (n : Nat) (pivots : List Nat) (flat : Array Int) : Option (Array Int) :=
  schurSymRunFlatLoop n pivots flat

def checkFlatRowLoop (n boundary i j : Nat) (flat : Array Int) : Bool :=
  if h : j < n then
    let vij := flat.getD (i * n + j) 0
    let ok :=
      if boundary ≤ i || boundary ≤ j then vij == 0
      else (0 ≤ vij) && (vij == flat.getD (j * n + i) 0)
    if ok then checkFlatRowLoop n boundary i (j + 1) flat else false
  else true
termination_by n - j

def checkFlatAllLoop (n boundary i : Nat) (flat : Array Int) : Bool :=
  if h : i < n then
    if checkFlatRowLoop n boundary i 0 flat then
      checkFlatAllLoop n boundary (i + 1) flat
    else false
  else true
termination_by n - i

def checkFlatShapeWellFormedSupported (n boundary : Nat) (flat : Array Int) : Bool :=
  (flat.size == n * n) && checkFlatAllLoop n boundary 0 flat

def signedPriceIntFlat (degMinus2 : Nat) (pos : Bool) (m b : Nat) (unpacked : Array Int) : Int :=
  let phase : Nat := if pos then 0 else 1
  let baseInt : Int := if pos then 0 else -640000000000
  baseInt + unpacked.getD (10 * (16 * (4 * degMinus2 + phase) + m) + b) 0 + 643200

def signedGramEntriesFlatLoop (n : Nat) (flat unpacked : Array Int)
    (upperPairs : Array (Nat × Nat × Nat)) (k : Nat)
    (acc : Array (Nat × Nat × Int × Int × Int)) : Array (Nat × Nat × Int × Int × Int) :=
  if h : k < upperPairs.size then
    let (i, j, m) := upperPairs[k]
    let val := flat.getD (i * n + j) 0
    let c : Int := 2 * (val.natAbs : Int)
    let pos := decide (0 ≤ val)
    let entry := (i, j,
      c * signedPriceIntFlat 0 pos m 0 unpacked,
      c * signedPriceIntFlat 0 pos m 1 unpacked,
      c * signedPriceIntFlat 0 pos m 2 unpacked)
    signedGramEntriesFlatLoop n flat unpacked upperPairs (k + 1) (acc.push entry)
  else acc
termination_by upperPairs.size - k

def signedCubicEntriesFlatLoop (n : Nat) (flat unpacked : Array Int)
    (upperPairs : Array (Nat × Nat × Nat)) (k : Nat)
    (acc : Array (Nat × Nat × Int × Int × Int × Int)) :
    Array (Nat × Nat × Int × Int × Int × Int) :=
  if h : k < upperPairs.size then
    let (i, j, m) := upperPairs[k]
    let val := flat.getD (i * n + j) 0
    let c : Int := 2 * (val.natAbs : Int)
    let pos := decide (0 ≤ val)
    let entry := (i, j,
      c * signedPriceIntFlat 1 pos m 0 unpacked,
      c * signedPriceIntFlat 1 pos m 1 unpacked,
      c * signedPriceIntFlat 1 pos m 2 unpacked,
      c * signedPriceIntFlat 1 pos m 3 unpacked)
    signedCubicEntriesFlatLoop n flat unpacked upperPairs (k + 1) (acc.push entry)
  else acc
termination_by upperPairs.size - k

/-- Complete compiled pure-row checker for `.gram` (`kTag = 0`) and `.cubic` (`kTag = 1`). -/
@[noinline] def checkPureFastFlat (pivots : List Nat) (unpacked : Array Int)
    (upperPairs : Array (Nat × Nat × Nat)) (tbl : Array (Nat × Nat × Nat))
    (kTag : Nat) (v : Array Int) (thresh : Int) : Bool :=
  let inp := buildInputFlat tbl v
  match runSymFlatDirect 69 pivots inp with
  | none => false
  | some flat =>
    if !checkFlatShapeWellFormedSupported 69 17 flat then false
    else if kTag == 0 then
      let entries := signedGramEntriesFlatLoop 69 flat unpacked upperPairs 0 (Array.mkEmpty upperPairs.size)
      checkSymInt2Sweep2 17 entries thresh
    else if kTag == 1 then
      let entries := signedCubicEntriesFlatLoop 69 flat unpacked upperPairs 0 (Array.mkEmpty upperPairs.size)
      checkSymInt3Sweep 17 entries thresh
    else false

end EarPureExt

/-! ### 13. Compiled direct-`Int` `EarArea` numeric & matrix kernel (`AreaPlainAll`, `EarAreaBank`, `EarAreaMeasured`, `EarLocalPaid`) -/

namespace EarArea

def prec12Int : Int := 1000000000000
def scale1M : Int := 1000000

def sumWeightedC (c : Array Int) (i stop : Nat) (w acc : Int) : Int :=
  if i < stop then sumWeightedC c (i + 1) stop w (acc + w * c.getD i 0)
  else acc
termination_by stop - i

def sumPhFee (c : Array Int) (phInt : Array Q) (k : Nat) (fee12 : Int) (feeExtra : Q) : Int × Q :=
  if k < 136 then
    let ck := c.getD (49 + k) 0
    if ck == 0 then sumPhFee c phInt (k + 1) fee12 feeExtra
    else
      let pk := phInt.getD k Q.zero
      if 1000000000000 % pk.den == 0 then
        let q := (1000000000000 / pk.den : Nat)
        sumPhFee c phInt (k + 1) (fee12 + ck * (pk.num * (q : Int))) feeExtra
      else
        sumPhFee c phInt (k + 1) fee12 (Q.add feeExtra (Q.mul ⟨ck, 1⟩ pk))
  else (fee12, feeExtra)
termination_by 136 - k

def checkNumericCommon (c : Array Int) (isPlain : Bool)
    (cap2 limit loss r43 r44 r45 lFace : Q) (phInt : Array Q)
    (extraRadInt : Int) (extraRadQ : Q) : Bool :=
  let c43 := c.getD 43 0
  let c44 := c.getD 44 0
  let c45 := c.getD 45 0
  let c46 := c.getD 46 0
  let c47 := c.getD 47 0
  let c48 := c.getD 48 0
  let radInt := sumWeightedC c 0 17 2 (sumWeightedC c 17 43 3 extraRadInt)
  let radQ0 := Q.mkNorm radInt 1
  let radBase :=
    Q.add (Q.add (Q.add radQ0 extraRadQ) (Q.mul ⟨c43, 1⟩ r43))
          (Q.add (Q.mul ⟨c44, 1⟩ r44) (Q.mul ⟨c45, 1⟩ r45))
  let radQ :=
    if isPlain then radBase
    else
      let lossQ :=
        Q.add (Q.mul ⟨c46, 1⟩ (Q.sub loss (Q.mul ⟨22, 1⟩ lFace)))
              (Q.add (Q.mul ⟨c47, 1⟩ (Q.sub loss (Q.mul ⟨13, 1⟩ lFace)))
                     (Q.mul ⟨c48, 1⟩ (Q.sub loss (Q.mul ⟨9, 1⟩ lFace))))
      Q.add radBase lossQ
  if !Q.le Q.zero radQ then false
  else
    let feeUnit := sumWeightedC c 254 271 1 0
    let (fee12, feeExtra) := sumPhFee c phInt 0 (feeUnit * prec12Int) Q.zero
    let feeQ := Q.add (Q.mkNorm fee12 1000000000000) feeExtra
    let lhs := Q.add (Q.mul radQ cap2) feeQ
    Q.lt lhs limit

/-- Exact integer `numeric` checker for base 271 cells, eliminating `accounts` / `Fin 271` VM sums. -/
@[noinline] def checkNumericBase (c : Array Int) (isPlain : Bool)
    (cap2 limit loss r43 r44 r45 lFace : Q) (phInt : Array Q) : Bool :=
  Simplex.allRangeFrom 0 185 (fun e => decide (0 ≤ c.getD e 0)) &&
  checkNumericCommon c isPlain cap2 limit loss r43 r44 r45 lFace phInt 0 Q.zero

/-- Direct integer `numeric` checker for `LocalPatch` cells without `Form` construction. -/
@[noinline] def checkNumericLocal (c : Array Int) (cap2 limit loss r43 r44 r45 lFace fCap : Q)
    (phInt : Array Q) (eLen hLen : Nat) : Bool :=
  Simplex.allRangeFrom 0 185 (fun e => decide (0 ≤ c.getD e 0)) &&
  Simplex.allRangeFrom 271 (eLen + hLen + 1) (fun e => decide (0 ≤ c.getD e 0)) &&
  let extraRadInt := sumWeightedC c 271 (271 + eLen) 4 (sumWeightedC c (271 + eLen) (271 + eLen + hLen) 3 0)
  let cCut := c.getD (271 + eLen + hLen) 0
  let extraRadQ := Q.mul ⟨cCut * (13 - (hLen : Int)), 1⟩ fCap
  checkNumericCommon c false cap2 limit loss r43 r44 r45 lFace phInt extraRadInt extraRadQ

/-- Direct integer `numeric` checker for `EarCore` (`Tags = Fin 310`) cells without `Form` construction. -/
@[noinline] def checkNumericCore (c : Array Int) (cap2 limit loss r43 r44 r45 lFace : Q)
    (phInt : Array Q) : Bool :=
  Simplex.allRangeFrom 0 185 (fun e => decide (0 ≤ c.getD e 0)) &&
  Simplex.allRangeFrom 271 13 (fun e => decide (0 ≤ c.getD e 0)) &&
  let extraRadInt := sumWeightedC c 271 284 3 0
  checkNumericCommon c false cap2 limit loss r43 r44 r45 lFace phInt extraRadInt Q.zero

def addEntryFlat (n : Nat) (M : Array Int) (r c : Nat) (d : Int) : Array Int :=
  let idx := r * n + c
  let cur := M.getD idx 0
  M.set! idx (cur + d)

def addAtomFlat (v : Nat) (M : Array Int) (k : Int) (tag a b : Nat) : Array Int :=
  let n := v + v
  let ax := a
  let ay := v + a
  let bx := b
  let by_ := v + b
  if tag == 0 then
    let k2 := 2 * k
    let M := addEntryFlat n M ax ax k2
    let M := addEntryFlat n M bx bx k2
    let M := addEntryFlat n M ax bx (-k2)
    let M := addEntryFlat n M bx ax (-k2)
    let M := addEntryFlat n M ay ay k2
    let M := addEntryFlat n M by_ by_ k2
    let M := addEntryFlat n M ay by_ (-k2)
    addEntryFlat n M by_ ay (-k2)
  else if tag == 1 then
    let M := addEntryFlat n M ax bx k
    let M := addEntryFlat n M bx ax k
    let M := addEntryFlat n M ay by_ k
    addEntryFlat n M by_ ay k
  else
    let M := addEntryFlat n M ax by_ k
    let M := addEntryFlat n M by_ ax k
    let M := addEntryFlat n M ay bx (-k)
    addEntryFlat n M bx ay (-k)

def addDetTriFlat (v : Nat) (M : Array Int) (sc : Int) (a b c : Nat) : Array Int :=
  let M := addAtomFlat v M sc 2 a b
  let M := addAtomFlat v M sc 2 b c
  addAtomFlat v M sc 2 c a

def addFanInnerLoopFlat (v : Nat) (sc : Int) (i cursor stop j : Nat) (M : Array Int) : Array Int :=
  if h : j < stop then
    let e := (cursor + j) % 9
    let M' := addDetTriFlat v M sc (34 + (e + 1) % 9) (34 + e) (17 + i)
    addFanInnerLoopFlat v sc i cursor stop (j + 1) M'
  else M
termination_by stop - j

def addFanLoopFlat (v : Nat) (sc : Int) (w : Array Nat) (n i cursor : Nat) (M : Array Int) : Array Int :=
  if h : i < n then
    let wi := w.getD i 0
    let M' := addFanInnerLoopFlat v sc i cursor (wi - 1) 0 M
    addFanLoopFlat v sc w n (i + 1) (cursor + (wi - 1)) M'
  else M
termination_by n - i

def addObjLoopFlat (v i : Nat) (M : Array Int) : Array Int :=
  if i < 17 then
    let j := (i + 1) % 17
    let M1 := addAtomFlat v M (-5000000000000000) 2 i j
    let M2 := addAtomFlat v M1 (-1250000000000000) 0 i j
    addObjLoopFlat v (i + 1) M2
  else M
termination_by 17 - i

def addHandLoopFlat (v : Nat) (c : Array Int) (i : Nat) (M : Array Int) : Array Int :=
  if i < 17 then
    let ci := c.getD i 0
    if ci == 0 then addHandLoopFlat v c (i + 1) M
    else
      let k := ci * scale1M
      let M1 := addAtomFlat v M k 0 i (17 + i)
      let M2 := addAtomFlat v M1 k 0 i (17 + (i + 1) % 17)
      addHandLoopFlat v c (i + 1) M2
  else M
termination_by 17 - i

def addFacialLoopFlat (v : Nat) (tbl : Array (Nat × Nat × Nat)) (c : Array Int) (j : Nat) (M : Array Int) : Array Int :=
  if j < 26 then
    let cj := c.getD (17 + j) 0
    if cj == 0 then addFacialLoopFlat v tbl c (j + 1) M
    else
      let k := cj * scale1M
      let (t1, t2, t3) := tbl.getD j (0, 0, 0)
      let M1 := addAtomFlat v M k 0 (43 + j) (17 + t1)
      let M2 := addAtomFlat v M1 k 0 (43 + j) (17 + t2)
      let M3 := addAtomFlat v M2 k 0 (43 + j) (17 + t3)
      addFacialLoopFlat v tbl c (j + 1) M3
  else M
termination_by 26 - j

def addArea17LoopFlat (v : Nat) (kO : Int) (i : Nat) (M : Array Int) : Array Int :=
  if i < 17 then
    let M1 := addAtomFlat v M kO 2 (17 + i) (17 + (i + 1) % 17)
    addArea17LoopFlat v kO (i + 1) M1
  else M
termination_by 17 - i

def addShellLoopFlat (v : Nat) (kh : Int) (s : Nat) (M : Array Int) : Array Int :=
  if s < 9 then
    let M1 := addAtomFlat v M kh 2 (34 + s) (34 + (s + 1) % 9)
    addShellLoopFlat v kh (s + 1) M1
  else M
termination_by 9 - s

def addIntervalLoopFlat (v : Nat) (phCos phSin c : Array Int) (k : Nat) (M : Array Int) : Array Int :=
  if k < 136 then
    let ck := c.getD (49 + k) 0
    if ck == 0 then addIntervalLoopFlat v phCos phSin c (k + 1) M
    else
      let qi := k / 8
      let qj := (qi + (k % 8 + 1)) % 17
      let M1 := addAtomFlat v M (-ck * phCos.getD k 0) 1 qi qj
      let M2 := addAtomFlat v M1 (-ck * phSin.getD k 0) 2 qi qj
      addIntervalLoopFlat v phCos phSin c (k + 1) M2
  else M
termination_by 136 - k

def addEqualFaceLoopFlat (v : Nat) (tbl : Array (Nat × Nat × Nat)) (c : Array Int) (m : Nat) (M : Array Int) : Array Int :=
  if m < 52 then
    let cm := c.getD (185 + m) 0
    if cm == 0 then addEqualFaceLoopFlat v tbl c (m + 1) M
    else
      let k := cm * scale1M
      let j := m / 2
      let (t1, t2, t3) := tbl.getD j (0, 0, 0)
      let tSucc := if m % 2 == 0 then t2 else t3
      let M1 := addAtomFlat v M k 0 (43 + j) (17 + tSucc)
      let M2 := addAtomFlat v M1 (-k) 0 (43 + j) (17 + t1)
      addEqualFaceLoopFlat v tbl c (m + 1) M2
  else M
termination_by 52 - m

def addEqualHandLoopFlat (v : Nat) (c : Array Int) (i : Nat) (M : Array Int) : Array Int :=
  if i < 17 then
    let ci := c.getD (237 + i) 0
    if ci == 0 then addEqualHandLoopFlat v c (i + 1) M
    else
      let k := ci * scale1M
      let M1 := addAtomFlat v M k 0 i (17 + i)
      let M2 := addAtomFlat v M1 (-k) 0 i (17 + (i + 1) % 17)
      addEqualHandLoopFlat v c (i + 1) M2
  else M
termination_by 17 - i

def addUnitLoopFlat (v : Nat) (c : Array Int) (i : Nat) (M : Array Int) : Array Int :=
  if i < 17 then
    let ci := c.getD (254 + i) 0
    if ci == 0 then addUnitLoopFlat v c (i + 1) M
    else
      let M1 := addAtomFlat v M (ci * scale1M) 1 i i
      addUnitLoopFlat v c (i + 1) M1
  else M
termination_by 17 - i

/-- Flat 1D integer builder for the base `(2v) × (2v)` matrix scaled by `2 * 10^6`. -/
@[noinline] def buildBaseMatrix2Flat (v : Nat) (addObj : Bool) (w : Array Nat)
    (tbl : Array (Nat × Nat × Nat)) (phCos phSin c : Array Int) : Array Int :=
  let n := v + v
  let M0 : Array Int := Array.replicate (n * n) 0
  let M1 := if addObj then addObjLoopFlat v 0 M0 else M0
  let M2 := addHandLoopFlat v c 0 M1
  let M3 := addFacialLoopFlat v tbl c 0 M2
  let c43 := c.getD 43 0
  let c44 := c.getD 44 0
  let c45 := c.getD 45 0
  let c46 := c.getD 46 0
  let c47 := c.getD 47 0
  let c48 := c.getD 48 0
  let M4 := if c43 == 0 then M3 else addArea17LoopFlat v (c43 * 500000) 0 M3
  let ch := c44 + c45 - c46 - c47
  let M5 := if ch == 0 then M4 else addShellLoopFlat v (ch * 500000) 0 M4
  let cfan := c45 - c46 - c48
  let M6 := if cfan == 0 then M5 else addFanLoopFlat v (cfan * 500000) w 17 0 0 M5
  let M7 := addIntervalLoopFlat v phCos phSin c 0 M6
  let M8 := addEqualFaceLoopFlat v tbl c 0 M7
  let M9 := addEqualHandLoopFlat v c 0 M8
  addUnitLoopFlat v c 0 M9

def addLocalEdgeLoopFlat (v : Nat) (edges : Array (Nat × Nat)) (c : Array Int) (u eLen : Nat) (M : Array Int) : Array Int :=
  if u < eLen then
    let cu := c.getD (271 + u) 0
    if cu == 0 then addLocalEdgeLoopFlat v edges c (u + 1) eLen M
    else
      let (a, b) := edges.getD u (0, 0)
      let M1 := addAtomFlat v M (cu * scale1M) 0 a b
      addLocalEdgeLoopFlat v edges c (u + 1) eLen M1
  else M
termination_by eLen - u

def addLocalFaceLoopFlat (v off : Nat) (faces : Array (Nat × Nat × Nat)) (c : Array Int)
    (cBase j hLen : Nat) (M : Array Int) : Array Int :=
  if j < hLen then
    let cj := c.getD (cBase + j) 0
    if cj == 0 then addLocalFaceLoopFlat v off faces c cBase (j + 1) hLen M
    else
      let k := cj * scale1M
      let (a, b, d) := faces.getD j (0, 0, 0)
      let wj := off + j
      let M1 := addAtomFlat v M k 0 wj a
      let M2 := addAtomFlat v M1 k 0 wj b
      let M3 := addAtomFlat v M2 k 0 wj d
      addLocalFaceLoopFlat v off faces c cBase (j + 1) hLen M3
  else M
termination_by hLen - j

def addLocalCutTriLoopFlat (v : Nat) (faces : Array (Nat × Nat × Nat)) (negKc : Int)
    (j hLen : Nat) (M : Array Int) : Array Int :=
  if j < hLen then
    let (a, b, d) := faces.getD j (0, 0, 0)
    let M1 := addDetTriFlat v M negKc a b d
    addLocalCutTriLoopFlat v faces negKc (j + 1) hLen M1
  else M
termination_by hLen - j

def addLocalEqLoopFlat (v off : Nat) (faces : Array (Nat × Nat × Nat)) (c : Array Int)
    (mBase m stop : Nat) (M : Array Int) : Array Int :=
  if m < stop then
    let cm := c.getD (mBase + m) 0
    if cm == 0 then addLocalEqLoopFlat v off faces c mBase (m + 1) stop M
    else
      let k := cm * scale1M
      let j := m / 2
      let (a, b, d) := faces.getD j (0, 0, 0)
      let wj := off + j
      let target := if m % 2 == 0 then b else d
      let M1 := addAtomFlat v M k 0 wj target
      let M2 := addAtomFlat v M1 (-k) 0 wj a
      addLocalEqLoopFlat v off faces c mBase (m + 1) stop M2
  else M
termination_by stop - m

def addPadDiagLoopFlat (v : Nat) (kp : Int) (i stop : Nat) (M : Array Int) : Array Int :=
  if i < stop then
    let M1 := addAtomFlat v M kp 1 i i
    addPadDiagLoopFlat v kp (i + 1) stop M1
  else M
termination_by stop - i

/-- Adds `LocalPatch` extra cells onto an existing `74 × 74` (`148 × 148` flat) matrix. -/
@[noinline] def addLocalExtraFlat (v off : Nat) (edges : Array (Nat × Nat))
    (faces : Array (Nat × Nat × Nat)) (M₀ c : Array Int) : Array Int :=
  let eLen := edges.size
  let hLen := faces.size
  let M1 := addLocalEdgeLoopFlat v edges c 0 eLen M₀
  let M2 := addLocalFaceLoopFlat v off faces c (271 + eLen) 0 hLen M1
  let cCut := c.getD (271 + eLen + hLen) 0
  let M3 :=
    if cCut == 0 then M2
    else
      let kc := cCut * 500000
      addLocalCutTriLoopFlat v faces (-kc) 0 hLen (addShellLoopFlat v kc 0 M2)
  let mBase := 271 + eLen + hLen + 1
  let M4 := addLocalEqLoopFlat v off faces c mBase 0 (2 * hLen) M3
  let cPad := c.getD (mBase + 2 * hLen) 0
  if cPad == 0 then M4 else addPadDiagLoopFlat v (cPad * scale1M) (off + hLen) 74 M4

/-- Adds `EarCore` (`Tags = Fin 310`) extra cells onto an existing `85 × 85` (`170 × 170` flat) matrix. -/
@[noinline] def addCoreExtraFlat (v : Nat) (triples : Array (Nat × Nat × Nat))
    (M₀ c : Array Int) : Array Int :=
  let M1 := addLocalFaceLoopFlat v 72 triples c 271 0 13 M₀
  addLocalEqLoopFlat v 72 triples c 284 0 26 M1

/-! ### 14. Fast flat sparse-row Cholesky + symmetric Gershgorin PD verifier -/

def collectRowNzFlat (C : Array Int) (rowBase col endCol : Nat)
    (acc : Array (Nat × Int)) : Array (Nat × Int) :=
  if h : col < endCol then
    let v := C.getD (rowBase + col) 0
    if v == 0 then collectRowNzFlat C rowBase (col + 1) endCol acc
    else collectRowNzFlat C rowBase (col + 1) endCol (acc.push (col, v))
  else acc
termination_by endCol - col

def dotSparseAt (C : Array Int) (rowBase : Nat) (nz : Array (Nat × Int))
    (k : Nat) (acc : Int) : Int :=
  if h : k < nz.size then
    let (col, v) := nz[k]
    let cVal := C.getD (rowBase + col) 0
    let acc' := if cVal == 0 then acc else acc + cVal * v
    dotSparseAt C rowBase nz (k + 1) acc'
  else acc
termination_by nz.size - k

def dotSelfSq (nz : Array (Nat × Int)) (k : Nat) (acc : Int) : Int :=
  if h : k < nz.size then
    let v := nz[k].2
    dotSelfSq nz (k + 1) (acc + v * v)
  else acc
termination_by nz.size - k

def cholRowCols (n : Nat) (S2 : Int) (B : Array Int) (nzRows : Array (Array (Nat × Int)))
    (diag : Array Int) (i iBase j : Nat) (C : Array Int) (nzi : Array (Nat × Int)) :
    Array Int × Array (Nat × Int) :=
  if h : j < i then
    let nzj := nzRows.getD j #[]
    let sub := dotSparseAt C iBase nzj 0 0
    let s := S2 * B.getD (iBase + j) 0 - sub
    if s == 0 then
      cholRowCols n S2 B nzRows diag i iBase (j + 1) C nzi
    else
      let cij := MatrixExt.divRoundInt s (diag.getD j 1)
      if cij == 0 then
        cholRowCols n S2 B nzRows diag i iBase (j + 1) C nzi
      else
        let C' := C.set! (iBase + j) cij
        cholRowCols n S2 B nzRows diag i iBase (j + 1) C' (nzi.push (j, cij))
  else (C, nzi)
termination_by i - j

def cholRowsLoop (n : Nat) (S2 eps : Int) (B : Array Int) (i : Nat)
    (C : Array Int) (nzRows : Array (Array (Nat × Int))) (diag : Array Int) : Option (Array Int) :=
  if i < n then
    let iBase := i * n
    let (C1, nzi) := cholRowCols n S2 B nzRows diag i iBase 0 C (Array.mkEmpty 32)
    let diag2 := S2 * B.getD (iBase + i) 0 - eps - dotSelfSq nzi 0 0
    if diag2 ≤ 0 then none
    else
      let d : Int := (diag2.toNat.sqrt : Int)
      if d ≤ 0 then none
      else
        let C2 := C1.set! (iBase + i) d
        cholRowsLoop n S2 eps B (i + 1) C2 (nzRows.push (nzi.push (i, d))) (diag.push d)
  else some C
termination_by n - i

def tryCholFlat (n : Nat) (S eps : Int) (B : Array Int) : Option (Array Int) :=
  cholRowsLoop n (S * S) eps B 0 (Array.replicate (n * n) 0) (Array.mkEmpty n) (Array.mkEmpty n)

def checkSymFlatJ (n : Nat) (B : Array Int) (i iBase j : Nat) : Bool :=
  if h : j < i then
    if B.getD (iBase + j) 0 == B.getD (j * n + i) 0 then
      checkSymFlatJ n B i iBase (j + 1)
    else false
  else true
termination_by i - j

def checkSymFlatI (n : Nat) (B : Array Int) (i : Nat) : Bool :=
  if h : i < n then
    if checkSymFlatJ n B i (i * n) 0 then
      checkSymFlatI n B (i + 1)
    else false
  else true
termination_by n - i

def buildNzRowsFlat (n : Nat) (C : Array Int) (i : Nat)
    (acc : Array (Array (Nat × Int))) : Array (Array (Nat × Int)) :=
  if h : i < n then
    let nzi := collectRowNzFlat C (i * n) 0 n (Array.mkEmpty 32)
    buildNzRowsFlat n C (i + 1) (acc.push nzi)
  else acc
termination_by n - i

def checkDiagPosFlat (n : Nat) (S2 : Int) (B : Array Int) (nzRows : Array (Array (Nat × Int)))
    (i : Nat) : Bool :=
  if h : i < n then
    let nzi := nzRows.getD i #[]
    let eii := S2 * B.getD (i * n + i) 0 - dotSelfSq nzi 0 0
    if 0 < eii then checkDiagPosFlat n S2 B nzRows (i + 1) else false
  else true
termination_by n - i

def certifyFillJ (n : Nat) (S2 : Int) (B C : Array Int)
    (nzRows : Array (Array (Nat × Int))) (i iBase j : Nat) (Eflat : Array Int) : Array Int :=
  if h : j < i then
    let nzj := nzRows.getD j #[]
    let dotIJ := dotSparseAt C iBase nzj 0 0
    let absE : Int := Int.ofNat (S2 * B.getD (iBase + j) 0 - dotIJ).natAbs
    let E1 := if absE == 0 then Eflat else Eflat.set! (iBase + j) absE
    let E2 := if absE == 0 then E1 else E1.set! (j * n + i) absE
    certifyFillJ n S2 B C nzRows i iBase (j + 1) E2
  else Eflat
termination_by i - j

def certifyFillI (n : Nat) (S2 : Int) (B C : Array Int)
    (nzRows : Array (Array (Nat × Int))) (i : Nat) (Eflat : Array Int) : Array Int :=
  if h : i < n then
    let E1 := certifyFillJ n S2 B C nzRows i (i * n) 0 Eflat
    certifyFillI n S2 B C nzRows (i + 1) E1
  else Eflat
termination_by n - i

def sumRowFlat (Eflat : Array Int) (rowBase endCol col : Nat) (acc : Int) : Int :=
  if col < endCol then
    sumRowFlat Eflat rowBase endCol (col + 1) (acc + Eflat.getD (rowBase + col) 0)
  else acc
termination_by endCol - col

def checkDomFlat (n : Nat) (S2 : Int) (B Eflat : Array Int)
    (nzRows : Array (Array (Nat × Int))) (i : Nat) : Bool :=
  if h : i < n then
    let iBase := i * n
    let nzi := nzRows.getD i #[]
    let eii := S2 * B.getD (iBase + i) 0 - dotSelfSq nzi 0 0
    let offSum := sumRowFlat Eflat iBase n 0 0
    if offSum < eii then checkDomFlat n S2 B Eflat nzRows (i + 1) else false
  else true
termination_by n - i

def certifyIntPDFlat (n : Nat) (S : Int) (B C : Array Int) : Bool :=
  if !(checkSymFlatI n B 0) then false
  else
    let S2 := S * S
    let nzRows := buildNzRowsFlat n C 0 (Array.mkEmpty n)
    if !(checkDiagPosFlat n S2 B nzRows 0) then false
    else
      let Eflat := certifyFillI n S2 B C nzRows 0 (Array.replicate (n * n) 0)
      checkDomFlat n S2 B Eflat nzRows 0

def minDiagFlatLoop (n : Nat) (B : Array Int) (i : Nat) (best : Int) : Int :=
  if h : i < n then
    let v := B.getD (i * n + i) 0
    minDiagFlatLoop n B (i + 1) (if i == 0 || v < best then v else best)
  else best
termination_by n - i

def minDiagFlat (n : Nat) (B : Array Int) : Int :=
  minDiagFlatLoop n B 0 0

def pdLoopFlat (n : Nat) (S : Int) (B : Array Int) (rem : Nat) (eps : Int) : Bool :=
  if rem = 0 then false
  else if eps ≤ 0 then false
  else
    match tryCholFlat n S eps B with
    | some C =>
      if certifyIntPDFlat n S B C then true
      else pdLoopFlat n S B (rem - 1) (eps / 8)
    | none => pdLoopFlat n S B (rem - 1) (eps / 8)
termination_by rem

@[noinline] def pdFastIntFlat (n : Nat) (qden : Int) (B : Array Int) : Bool :=
  let md := max qden (minDiagFlat n B)
  if pdLoopFlat n 1000000 B 18 (1000000 * 1000000 * md / 100000) then true
  else if pdLoopFlat n 1024 B 18 (1024 * 1024 * md / 1000) then true
  else pdLoopFlat n 1000000000000 B 25 (1000000000000 * 1000000000000 * md / 100000)

/-! ### 15. Fast pair-reversed real symmetric Schur PD verifier -/

def collectActiveReal (rowA : Array Int) (n pos : Nat) (acc : Array Nat) : Array Nat :=
  if pos < n then
    let acc' := if rowA.getD pos 0 != 0 then acc.push pos else acc
    collectActiveReal rowA n (pos + 1) acc'
  else acc
termination_by n - pos

def updateRowOffDiagReal (rowAk : Array Int) (active : Array Nat)
    (aki p : Int) (v : Nat) (rowAi : Array Int) : Array Int :=
  if hv : v < active.size then
    let j := active[v]
    let akj := rowAk.getD j 0
    let newA := rowAi.getD j 0 - (aki * akj) / p
    updateRowOffDiagReal rowAk active aki p (v + 1) (rowAi.set! j newA)
  else rowAi
termination_by active.size - v

def updateActiveRowsReal (rowAk : Array Int) (active : Array Nat)
    (p diagPen : Int) (u : Nat) (A : Array (Array Int)) : Array (Array Int) :=
  if hu : u < active.size then
    let i := active[u]
    let aki := rowAk.getD i 0
    let rowAi := A.getD i #[]
    let A := A.set! i #[]
    let diagNew := rowAi.getD i 0 - (aki * aki + p - 1) / p - diagPen
    let rowAi := rowAi.set! i diagNew
    let rowAi := updateRowOffDiagReal rowAk active aki p (u + 1) rowAi
    updateActiveRowsReal rowAk active p diagPen (u + 1) (A.set! i rowAi)
  else A
termination_by active.size - u

def runSchurReal (n k : Nat) (A : Array (Array Int)) : Bool :=
  if k < n then
    let rowAk := A.getD k #[]
    let p := rowAk.getD k 0
    if p == 0 then
      let active := collectActiveReal rowAk n (k + 1) #[]
      if active.size == 0 then runSchurReal n (k + 1) A else false
    else if 0 < p then
      let active := collectActiveReal rowAk n (k + 1) #[]
      let cnt := active.size
      if cnt == 0 then runSchurReal n (k + 1) A
      else
        let diagPen : Int := 2 * Int.ofNat (cnt - 1)
        let A' := updateActiveRowsReal rowAk active p diagPen 0 A
        runSchurReal n (k + 1) A'
    else false
  else true
termination_by n - k

@[inline] def pairPerm (v i : Nat) : Nat :=
  let k := v - 1 - i / 2
  if i % 2 == 0 then k else v + k

def extractPairRow (v n : Nat) (M : Array Int) (i j : Nat) (acc : Array Int) : Array Int :=
  if j < n then
    let oi := pairPerm v i
    let oj := pairPerm v j
    let val := M.getD (oi * n + oj) 0
    extractPairRow v n M i (j + 1) (acc.push (if i == j then val - 1 else val))
  else acc
termination_by n - j

def extractPair (v : Nat) (M : Array Int) (i : Nat) (acc : Array (Array Int)) : Array (Array Int) :=
  let n := v + v
  if i < n then extractPair v M (i + 1) (acc.push (extractPairRow v n M i 0 (Array.mkEmpty n)))
  else acc
termination_by (v + v) - i

def checkSymRowReal (n : Nat) (A : Array (Array Int)) (i j : Nat) : Bool :=
  if j < n then
    if (A.getD i #[]).getD j 0 == (A.getD j #[]).getD i 0 then checkSymRowReal n A i (j + 1) else false
  else true
termination_by n - j

def checkSymFromReal (n : Nat) (A : Array (Array Int)) (i : Nat) : Bool :=
  if i < n then
    if checkSymRowReal n A i (i + 1) then checkSymFromReal n A (i + 1) else false
  else true
termination_by n - i

@[noinline] def schurPairFast (v : Nat) (M : Array Int) : Bool :=
  let n := v + v
  let A := extractPair v M 0 (Array.mkEmpty n)
  checkSymFromReal n A 0 && runSchurReal n 0 A

end EarArea

namespace CertOracle

def scale48 : Int := (2 ^ 48 : Int)

@[inline] def isub (a b : Int × Int) : Int × Int := (a.1 - b.2, a.2 - b.1)
@[inline] def iadd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

@[inline] def isq (a : Int × Int) : Int × Int :=
  if 0 ≤ a.1 then (a.1 * a.1, a.2 * a.2)
  else if a.2 ≤ 0 then (a.2 * a.2, a.1 * a.1)
  else (0, max (a.1 * a.1) (a.2 * a.2))

@[inline] def imul (a b : Int × Int) : Int × Int :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

@[inline] def idivS (S : Int) (a : Int × Int) : Int × Int :=
  (a.1 / S, a.2 / S + 1)

@[inline] def imul48 (a b : Int × Int) : Int × Int := idivS scale48 (imul a b)
@[inline] def isq48 (a : Int × Int) : Int × Int := idivS scale48 (isq a)

@[inline] def toIBounds48 (S : Bounds) : Int × Int :=
  (S.lo.num * scale48 / (S.lo.den : Int), S.hi.num * scale48 / (S.hi.den : Int) + 1)

@[inline] def sqrtPair48 (radIn48 : Int × Int) : Int × Int :=
  let radLo := if radIn48.1 ≤ 0 then 0 else (Nat.sqrt ((radIn48.1 * scale48).toNat) : Int)
  let radHi := if radIn48.2 ≤ 0 then 0 else ((Nat.sqrt ((radIn48.2 * scale48).toNat) + 1 : Nat) : Int)
  (radLo, radHi)

@[inline] def invRange48 (S : Bounds) : Int × Int :=
  ((S.hi.den : Int) * scale48 / S.hi.num, (S.lo.den : Int) * scale48 / S.lo.num + 1)

@[inline] def momentBr48 (linI quadI t2I sI s2I invSI yI : Int × Int) : Int × Int :=
  let z := idivS 2 (imul48 (isub (isub t2I s2I) yI) invSI)
  let z2 := isq48 z
  let yHalf := idivS 2 yI
  iadd (imul48 z linI) (imul48 (imul48 sI (isub z2 yHalf)) quadI)

@[inline] def polyCorner48 (linI quadI : Int × Int) (kHalf : Bool) (eLo sPt wPt : Int) : Int :=
  let tLin := (if 0 ≤ wPt then linI.2 * wPt else linI.1 * wPt) / scale48 + 1
  let w2Hi := if kHalf then (wPt * wPt) / (2 * scale48) + 1 else (wPt * wPt) / scale48 + 1
  let f := w2Hi - eLo
  let tQuad :=
    if 0 ≤ f then ((quadI.2 * sPt / scale48 + 1) * f) / scale48 + 1
    else ((quadI.1 * sPt / scale48) * f) / scale48 + 1
  tLin + tQuad

@[inline] def corners48 (linI quadI : Int × Int) (kHalf : Bool) (eLo : Int) (sI wI : Int × Int) : Int :=
  max (max (polyCorner48 linI quadI kHalf eLo sI.1 wI.1) (polyCorner48 linI quadI kHalf eLo sI.2 wI.1))
      (max (polyCorner48 linI quadI kHalf eLo sI.1 wI.2) (polyCorner48 linI quadI kHalf eLo sI.2 wI.2))

@[inline] def mulU54 (a b : UInt64) : UInt64 :=
  let aHi := a >>> 27
  let aLo := a &&& 0x7ffffff
  let bHi := b >>> 27
  let bLo := b &&& 0x7ffffff
  let mid := aHi * bLo + aLo * bHi + ((aLo * bLo) >>> 27)
  aHi * bHi + (mid >>> 27)

@[inline] def s54U : UInt64 := 18014398509481984
@[inline] def piHalf54U : UInt64 := 28296951008113760
@[inline] def piQtr54U : UInt64 := 14148475504056880
@[inline] def maxU40U : UInt64 := 1759218604441

@[inline] def cosSinSmall54U (v : UInt64) : UInt64 × UInt64 :=
  let x2 := mulU54 v v
  let c := s54U - mulU54 x2 s54U / 306
  let c := s54U - mulU54 x2 c / 240
  let c := s54U - mulU54 x2 c / 182
  let c := s54U - mulU54 x2 c / 132
  let c := s54U - mulU54 x2 c / 90
  let c := s54U - mulU54 x2 c / 56
  let c := s54U - mulU54 x2 c / 30
  let c := s54U - mulU54 x2 c / 12
  let c := s54U - (mulU54 x2 c >>> 1)
  let s := s54U - mulU54 x2 s54U / 272
  let s := s54U - mulU54 x2 s / 210
  let s := s54U - mulU54 x2 s / 156
  let s := s54U - mulU54 x2 s / 110
  let s := s54U - mulU54 x2 s / 72
  let s := s54U - mulU54 x2 s / 42
  let s := s54U - mulU54 x2 s / 20
  let s := s54U - mulU54 x2 s / 6
  (c, mulU54 v s)

@[inline] def cosSin54U (u : UInt64) : UInt64 × UInt64 :=
  if u ≤ piQtr54U then cosSinSmall54U u
  else
    let (c, s) := cosSinSmall54U (piHalf54U - u)
    (s, c)

@[inline] def divU54 (num den : UInt64) : UInt64 := Id.run do
  if num == 0 || den == 0 then return 0
  let mut sh : UInt64 := 0
  let mut n := num
  let lim : UInt64 := (1 : UInt64) <<< 56
  while sh < 54 && n < lim do
    let step := if 54 - sh < 8 then 54 - sh else 8
    n := n <<< step
    sh := sh + step
  let rem := 54 - sh
  if rem == 0 then return n / den
  let d := den >>> rem
  if d == 0 then return piHalf54U
  return n / d

@[inline] def isqrt64 (n : UInt64) : UInt64 := Id.run do
  if n == 0 then return 0
  let mut x : UInt64 :=
    if n < ((1 : UInt64) <<< 16) then (1 : UInt64) <<< 8
    else if n < ((1 : UInt64) <<< 32) then (1 : UInt64) <<< 16
    else if n < ((1 : UInt64) <<< 48) then (1 : UInt64) <<< 24
    else (1 : UInt64) <<< 32
  for _ in [0:12] do
    let nx := (x + n / x) >>> 1
    if nx == 0 || nx ≥ x then break
    x := nx
  return x

@[inline] def s48I : Int64 := (1 : Int64) <<< 48
@[inline] def s48U : UInt64 := (1 : UInt64) <<< 48

@[inline] def absU64 (x : Int64) : UInt64 :=
  if x < 0 then (0 - x).toUInt64 else x.toUInt64

@[inline] def mulU48Lo (a b : UInt64) : UInt64 :=
  let aHi := a >>> 24
  let aLo := a &&& 0xffffff
  let bHi := b >>> 24
  let bLo := b &&& 0xffffff
  let mid := aHi * bLo + aLo * bHi + ((aLo * bLo) >>> 24)
  aHi * bHi + (mid >>> 24)

@[inline] def mul48Lo64 (x y : Int64) : Int64 :=
  let p := mulU48Lo (absU64 x) (absU64 y)
  if (x < 0) != (y < 0) then -(p + 2).toInt64 else p.toInt64

@[inline] def mul48Hi64 (x y : Int64) : Int64 :=
  let p := mulU48Lo (absU64 x) (absU64 y)
  if (x < 0) != (y < 0) then -(p.toInt64) else (p + 2).toInt64

@[inline] def isub64 (a b : Int64 × Int64) : Int64 × Int64 := (a.1 - b.2, a.2 - b.1)
@[inline] def iadd64 (a b : Int64 × Int64) : Int64 × Int64 := (a.1 + b.1, a.2 + b.2)

@[inline] def idiv2_64 (a : Int64 × Int64) : Int64 × Int64 :=
  let lo := if a.1 < 0 then (a.1 - 1) / 2 else a.1 / 2
  let hi := if a.2 < 0 then a.2 / 2 else (a.2 + 1) / 2
  (lo, hi + 1)

@[inline] def idiv4_64 (a : Int64 × Int64) : Int64 × Int64 :=
  let lo := if a.1 < 0 then (a.1 - 3) / 4 else a.1 / 4
  let hi := if a.2 < 0 then a.2 / 4 else (a.2 + 3) / 4
  (lo, hi + 1)

@[inline] def imul48_64 (a b : Int64 × Int64) : Int64 × Int64 :=
  let lo := min (min (mul48Lo64 a.1 b.1) (mul48Lo64 a.1 b.2))
                (min (mul48Lo64 a.2 b.1) (mul48Lo64 a.2 b.2))
  let hi := max (max (mul48Hi64 a.1 b.1) (mul48Hi64 a.1 b.2))
                (max (mul48Hi64 a.2 b.1) (mul48Hi64 a.2 b.2))
  (lo, hi)

@[inline] def isq48_64 (a : Int64 × Int64) : Int64 × Int64 :=
  if 0 ≤ a.1 then (mul48Lo64 a.1 a.1, mul48Hi64 a.2 a.2)
  else if a.2 ≤ 0 then (mul48Lo64 a.2 a.2, mul48Hi64 a.1 a.1)
  else (0, max (mul48Hi64 a.1 a.1) (mul48Hi64 a.2 a.2))

@[inline] def sqrt48U64 (x48 : Int64) : Int64 × Int64 :=
  if x48 ≤ 0 then (0, 0)
  else if x48 ≥ s48I then (s48I, s48I + 1)
  else
    let x62 : UInt64 := x48.toUInt64 <<< 14
    let y0 := isqrt64 x62
    let r := x62 - y0 * y0
    let delta := if y0 > 0 then (r <<< 17) / (y0 <<< 1) else 0
    let val := (y0 <<< 17) + delta
    let lo := if val ≥ 2 then (val - 2).toInt64 else 0
    (lo, (val + 2).toInt64)

@[inline] def sqrtPair48_64 (radIn : Int64 × Int64) : Int64 × Int64 :=
  ((sqrt48U64 radIn.1).1, (sqrt48U64 radIn.2).2)

@[inline] def inv48FromS54 (s54 : UInt64) : UInt64 :=
  let base : UInt64 := (1 : UInt64) <<< 56
  let q0 := base / s54
  let r0 := base % s54
  let r1 := r0 <<< 8; let q1 := (q0 <<< 8) + r1 / s54; let r1 := r1 % s54
  let r2 := r1 <<< 8; let q2 := (q1 <<< 8) + r2 / s54; let r2 := r2 % s54
  let r3 := r2 <<< 8; let q3 := (q2 <<< 8) + r3 / s54; let r3 := r3 % s54
  let r4 := r3 <<< 8; let q4 := (q3 <<< 8) + r4 / s54; let r4 := r4 % s54
  let r5 := r4 <<< 8; let q5 := (q4 <<< 8) + r5 / s54; let r5 := r5 % s54
  let r6 := r5 <<< 6
  (q5 <<< 6) + r6 / s54

@[inline] def momentBr48_64 (linI quadI t2I sI s2I invSI yI : Int64 × Int64) : Int64 × Int64 :=
  let z := idiv2_64 (imul48_64 (isub64 (isub64 t2I s2I) yI) invSI)
  let z2 := isq48_64 z
  let yHalf := idiv2_64 yI
  iadd64 (imul48_64 z linI) (imul48_64 (imul48_64 sI (isub64 z2 yHalf)) quadI)

@[inline] def polyCorner48_64 (linI quadI : Int64 × Int64) (kHalf : Bool)
    (eLo sPt wPt : Int64) : Int64 :=
  let tLin := if 0 ≤ wPt then mul48Hi64 linI.2 wPt else mul48Hi64 linI.1 wPt
  let w2Hi :=
    let w2 := mul48Hi64 wPt wPt
    if kHalf then (if w2 < 0 then w2 / 2 else (w2 + 1) / 2) + 1 else w2
  let f := w2Hi - eLo
  let tQuad :=
    if 0 ≤ f then mul48Hi64 (mul48Hi64 quadI.2 sPt) f
    else mul48Hi64 (mul48Lo64 quadI.1 sPt) f
  tLin + tQuad

@[inline] def corners48_64 (linI quadI : Int64 × Int64) (kHalf : Bool)
    (eLo : Int64) (sI wI : Int64 × Int64) : Int64 :=
  max (max (polyCorner48_64 linI quadI kHalf eLo sI.1 wI.1) (polyCorner48_64 linI quadI kHalf eLo sI.2 wI.1))
      (max (polyCorner48_64 linI quadI kHalf eLo sI.1 wI.2) (polyCorner48_64 linI quadI kHalf eLo sI.2 wI.2))

def acosBisect (cLo54 lo hi : Nat) : Nat → Nat
  | 0 => hi
  | k + 1 =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if (TrigFast.cos54Off mid 1099511627776).2 + 16 ≤ cLo54 then acosBisect cLo54 lo mid k
      else acosBisect cLo54 mid hi k

def acosUpper40FastU (c54 : UInt64) : Option UInt64 := Id.run do
  if c54 ≥ s54U then return some 0
  if c54 ≤ 64 then return some ((piHalf54U >>> 14) + 64)
  let mut u : UInt64 :=
    if c54 ≥ (s54U >>> 1) then
      let d := s54U - c54
      let u0 := isqrt64 (d <<< 1) <<< 27
      let u1 := u0 + mulU54 u0 (d / 12)
      if u1 ≤ piHalf54U then u1 else piHalf54U
    else
      let c2 := mulU54 c54 c54
      let c3 := mulU54 c2 c54
      piHalf54U - c54 - c3 / 6
  for _ in [0:5] do
    let (cu, su) := cosSin54U u
    if cu ≥ c54 then
      let diff := cu - c54
      if diff ≤ 8 || su ≤ 1024 then break
      let step := divU54 diff su
      let nu := u + step
      u := if nu ≤ piHalf54U then nu else piHalf54U
    else
      let diff := c54 - cu
      if diff ≤ 8 || su ≤ 1024 then break
      let step := divU54 diff su
      u := if step < u then u - step else 0
  let u40 := let t := (u >>> 14) + 16; if t ≤ maxU40U then t else maxU40U
  let u54c := u40 <<< 14
  if u54c > piHalf54U then return some u40
  let (cu, _) := cosSin54U u54c
  if cu + 16 ≤ c54 then return some u40
  let u40b := let t := u40 + 64; if t ≤ maxU40U then t else maxU40U
  let u54b := u40b <<< 14
  if u54b > piHalf54U then return some u40b
  let (cub, _) := cosSin54U u54b
  if cub + 16 ≤ c54 then return some u40b
  return none

def acosUpper40 (cNum : Int) (cDen : Nat) : Option Int :=
  if cDen == 0 then none
  else if (cDen : Int) ≤ cNum then some 0
  else if cNum < 0 then none
  else
    let cRaw54 : Nat := (cNum.toNat * TrigFast.S54N) / cDen
    match acosUpper40FastU (UInt64.ofNat cRaw54) with
    | some u40 => some (u40.toNat : Int)
    | none =>
      let cLo54 : Nat := cRaw54 + 4 * TrigFast.S54N
      let u := acosBisect cLo54 0 1759218604441 42
      if (TrigFast.cos54Off u 1099511627776).2 + 16 ≤ cLo54 then
        some ((min 1759218604441 (u + 64) : Nat) : Int)
      else none

def evalMom (tI t2I linI quadI ecc2I : Int × Int) (S : Bounds) (loAng : Option Int) : Option (Int × Int) :=
  if 0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : Int) then
    let uOpt := match loAng with | some u => some u | none => acosUpper40 S.lo.num (2 * S.lo.den)
    match uOpt with
    | some u40 =>
      let sI := toIBounds48 S
      let s2I := isq48 sI
      let radI := sqrtPair48 (isub (scale48, scale48) (idivS 4 s2I))
      let invSI := invRange48 S
      let yLowI := isq48 (isub tI sI)
      let br1 := momentBr48 linI quadI t2I sI s2I invSI yLowI
      let m1 := (imul48 radI br1).2
      let br2 := momentBr48 linI quadI t2I sI s2I invSI ecc2I
      let m2 := (imul48 radI br2).2
      some (u40 * 256 + max m1 m2, u40)
    | none => none
  else none

def evalCov (tI t2me linI quadI eccI : Int × Int) (e1Lo : Int) (S : Bounds) (loAng : Option Int) : Option (Int × Int) :=
  if 0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : Int) then
    let uOpt := match loAng with | some u => some u | none => acosUpper40 S.lo.num (2 * S.lo.den)
    match uOpt with
    | some u40 =>
      let sI := toIBounds48 S
      let s2I := isq48 sI
      let radI := sqrtPair48 (isub (scale48, scale48) (idivS 4 s2I))
      let invSI := invRange48 S
      let w0I := (max (-eccI.2) (tI.1 - sI.2), min eccI.2 (tI.2 - sI.1))
      let w1I := isub (idivS 2 (imul48 t2me invSI)) (idivS 2 sI)
      let pk48 := max (corners48 linI quadI true 0 sI w0I) (corners48 linI quadI false e1Lo sI w1I)
      let m48 := (if 0 ≤ pk48 then radI.2 * pk48 else radI.1 * pk48) / scale48 + 1
      some (u40 * 256 + m48, u40)
    | none => none
  else none

def serializeAux (nodes : Array (Int × Nat × Nat)) (idx : Nat) : Nat → Array Int → Array Int
  | 0, acc => acc
  | fuel + 1, acc =>
    let (u, l, r) := nodes.getD idx (0, 0, 0)
    if r == 0 then acc.push u
    else
      let acc1 := acc.push (-1)
      let acc2 := serializeAux nodes l fuel acc1
      serializeAux nodes r fuel acc2

def searchSplit (evalFn : Bounds → Option Int → Option (Int × Int))
    (s0 : Bounds) (ampMul rhs : Int) (maxDepth maxIters : Nat) : Array Int := Id.run do
  let some (v0, u0) := evalFn s0 none | return #[]
  if v0 * ampMul ≤ rhs then return #[u0]
  if maxDepth == 0 then return #[]
  let mut gs := s0
  let mut gu : Option Int := some u0
  let mut gd := 0
  while gd < maxDepth do
    let sL := gs.leftHalf
    let sR := gs.rightHalf
    let some (vL, uL) := evalFn sL gu | return #[]
    let some (vR, uR) := evalFn sR none | return #[]
    if vL * ampMul ≤ rhs && vR * ampMul ≤ rhs then
      if gd == 0 then return #[-1, uL, uR]
      else break
    if vL ≥ vR then
      gs := sL; gu := some uL
      if gd + 1 == maxDepth && vL * ampMul > rhs then return #[]
    else
      gs := sR; gu := some uR
      if gd + 1 == maxDepth && vR * ampMul > rhs then return #[]
    gd := gd + 1
  let mut treeNodes : Array (Int × Nat × Nat) := #[(u0, 0, 0)]
  let mut active : Array (Int × Bounds × Option Int × Nat × Nat) := #[(v0, s0, some u0, 0, 0)]
  let mut iter := 0
  while iter < maxIters do
    if active.isEmpty then
      return serializeAux treeNodes 0 (maxDepth + 4) #[]
    let mut bestIdx := 0
    let mut bestVal := active[0]!.1
    for i in [1:active.size] do
      let v := active[i]!.1
      if v > bestVal then
        bestVal := v
        bestIdx := i
    let (_, curS, curU, curD, curId) := active[bestIdx]!
    if curD ≥ maxDepth then return #[]
    let last := active.back!
    active := active.pop
    if bestIdx < active.size then
      active := active.set! bestIdx last
    let sL := curS.leftHalf
    let sR := curS.rightHalf
    let some (vL, uL) := evalFn sL curU | return #[]
    let some (vR, uR) := evalFn sR none | return #[]
    let idL := treeNodes.size
    treeNodes := treeNodes.push (uL, 0, 0)
    let idR := treeNodes.size
    treeNodes := treeNodes.push (uR, 0, 0)
    treeNodes := treeNodes.set! curId (-1, idL, idR)
    if vL * ampMul > rhs then
      active := active.push (vL, sL, some uL, curD + 1, idL)
    if vR * ampMul > rhs then
      active := active.push (vR, sR, some uR, curD + 1, idR)
    iter := iter + 1
  if active.isEmpty then
    return serializeAux treeNodes 0 (maxDepth + 4) #[]
  return #[]

@[inline] def acosU40FromS54 (lo54 : UInt64) : Option UInt64 :=
  match acosUpper40FastU (lo54 >>> 1) with
  | some u => some u
  | none =>
    match acosUpper40 (lo54.toNat : Int) (2 * TrigFast.S54N) with
    | some u => some (UInt64.ofNat u.toNat)
    | none => none

def evalMomU64 (tI t2I linI quadI ecc2I : Int64 × Int64)
    (lo54 hi54 : UInt64) (loAng : Option UInt64) : Option (Int64 × UInt64) :=
  let uOpt := match loAng with | some u => some u | none => acosU40FromS54 lo54
  match uOpt with
  | none => none
  | some u40 =>
    let sI : Int64 × Int64 := ((lo54 >>> 6).toInt64, ((hi54 >>> 6) + 1).toInt64)
    let s2I := isq48_64 sI
    let radI := sqrtPair48_64 (isub64 (s48I, s48I) (idiv4_64 s2I))
    let invSI : Int64 × Int64 := ((inv48FromS54 hi54).toInt64, ((inv48FromS54 lo54) + 1).toInt64)
    let yLowI := isq48_64 (isub64 tI sI)
    let br1 := momentBr48_64 linI quadI t2I sI s2I invSI yLowI
    let m1 := (imul48_64 radI br1).2
    let br2 := momentBr48_64 linI quadI t2I sI s2I invSI ecc2I
    let m2 := (imul48_64 radI br2).2
    some ((u40.toInt64 <<< 8) + max m1 m2, u40)

def evalCovU64 (tI t2me linI quadI eccI : Int64 × Int64) (e1Lo : Int64)
    (lo54 hi54 : UInt64) (loAng : Option UInt64) : Option (Int64 × UInt64) :=
  let uOpt := match loAng with | some u => some u | none => acosU40FromS54 lo54
  match uOpt with
  | none => none
  | some u40 =>
    let sI : Int64 × Int64 := ((lo54 >>> 6).toInt64, ((hi54 >>> 6) + 1).toInt64)
    let s2I := isq48_64 sI
    let radI := sqrtPair48_64 (isub64 (s48I, s48I) (idiv4_64 s2I))
    let invSI : Int64 × Int64 := ((inv48FromS54 hi54).toInt64, ((inv48FromS54 lo54) + 1).toInt64)
    let w0I : Int64 × Int64 := (max (-eccI.2) (tI.1 - sI.2), min eccI.2 (tI.2 - sI.1))
    let w1I := isub64 (idiv2_64 (imul48_64 t2me invSI)) (idiv2_64 sI)
    let pk48 := max (corners48_64 linI quadI true 0 sI w0I) (corners48_64 linI quadI false e1Lo sI w1I)
    let m48 := if 0 ≤ pk48 then mul48Hi64 radI.2 pk48 else mul48Hi64 radI.1 pk48
    some ((u40.toInt64 <<< 8) + m48, u40)

def searchSplitU64 (evalFn : UInt64 → UInt64 → Option UInt64 → Option (Int64 × UInt64))
    (sLo54 sHi54 : UInt64) (thresh : Int64) (maxDepth maxIters : Nat) : Array Int := Id.run do
  let some (v0, u0) := evalFn sLo54 sHi54 none | return #[]
  if v0 ≤ thresh then return #[(u0.toNat : Int)]
  if maxDepth == 0 then return #[]
  let failCut : Int64 := thresh + 65536
  let mid0 := (sLo54 + sHi54) >>> 1
  if let some (vp, _) := evalFn mid0 mid0 none then
    if vp > failCut then return #[]
  if let some (vp, _) := evalFn sLo54 sLo54 (some u0) then
    if vp > failCut then return #[]
  if let some (vp, _) := evalFn sHi54 sHi54 none then
    if vp > failCut then return #[]
  let mut gLo := sLo54
  let mut gHi := sHi54
  let mut gu : Option UInt64 := some u0
  let mut gd := 0
  while gd < maxDepth do
    let mid := (gLo + gHi) >>> 1
    let lHi := if mid < gHi then mid + 1 else gHi
    let some (vL, uL) := evalFn gLo lHi gu | return #[]
    let some (vR, uR) := evalFn mid gHi none | return #[]
    if vL ≤ thresh && vR ≤ thresh then
      if gd == 0 then return #[-1, (uL.toNat : Int), (uR.toNat : Int)]
      else break
    if vL ≥ vR then
      gHi := lHi; gu := some uL
      if gd + 1 == maxDepth && vL > thresh then return #[]
    else
      gLo := mid; gu := some uR
      if gd + 1 == maxDepth && vR > thresh then return #[]
    gd := gd + 1
  let mut treeNodes : Array (Int × Nat × Nat) := #[((u0.toNat : Int), 0, 0)]
  let mut active : Array (Int64 × UInt64 × UInt64 × Option UInt64 × Nat × Nat) :=
    #[(v0, sLo54, sHi54, some u0, 0, 0)]
  let mut iter := 0
  while iter < maxIters do
    if active.isEmpty then
      return serializeAux treeNodes 0 (maxDepth + 4) #[]
    let mut bestIdx := 0
    let mut bestVal := active[0]!.1
    for i in [1:active.size] do
      let v := active[i]!.1
      if v > bestVal then
        bestVal := v
        bestIdx := i
    let (_, curLo, curHi, curU, curD, curId) := active[bestIdx]!
    if curD ≥ maxDepth then return #[]
    let last := active.back!
    active := active.pop
    if bestIdx < active.size then
      active := active.set! bestIdx last
    let mid := (curLo + curHi) >>> 1
    if curD ≥ 2 then
      if let some (vm, _) := evalFn mid mid none then
        if vm > failCut then return #[]
    let lHi := if mid < curHi then mid + 1 else curHi
    let some (vL, uL) := evalFn curLo lHi curU | return #[]
    let some (vR, uR) := evalFn mid curHi none | return #[]
    let idL := treeNodes.size
    treeNodes := treeNodes.push ((uL.toNat : Int), 0, 0)
    let idR := treeNodes.size
    treeNodes := treeNodes.push ((uR.toNat : Int), 0, 0)
    treeNodes := treeNodes.set! curId (-1, idL, idR)
    if vL > thresh then
      active := active.push (vL, curLo, lHi, some uL, curD + 1, idL)
    if vR > thresh then
      active := active.push (vR, mid, curHi, some uR, curD + 1, idR)
    iter := iter + 1
  if active.isEmpty then
    return serializeAux treeNodes 0 (maxDepth + 4) #[]
  return #[]

@[inline] def fits54 (x : Int) : Bool :=
  let lim : Int := 18014398509481984
  (0 - lim) ≤ x && x ≤ lim

@[noinline] def findMomSplit
    (tI1 tI2 t2I1 t2I2 lin1 lin2 quad1 quad2 e2_1 e2_2 ampMul capRhs sLoN : Int)
    (sLoD : Nat) (sHiN : Int) (sHiD : Nat) (fuel : Nat) : Array Int :=
  if 0 < sLoN && 0 < sLoD && 0 < sHiD && sHiN ≤ 2 * (sHiD : Int) && 0 < ampMul &&
      fits54 tI1 && fits54 tI2 && fits54 t2I1 && fits54 t2I2 &&
      fits54 lin1 && fits54 lin2 && fits54 quad1 && fits54 quad2 &&
      fits54 e2_1 && fits54 e2_2 then
    let sLo54N := (sLoN.toNat * TrigFast.S54N) / sLoD
    let sHi54N := min (2 * TrigFast.S54N) ((sHiN.toNat * TrigFast.S54N + sHiD - 1) / sHiD)
    let thInt := Int.fdiv capRhs ampMul
    let lim58 : Int := 288230376151711744
    if (1 <<< 48) ≤ sLo54N && sLo54N ≤ sHi54N && (0 - lim58) ≤ thInt && thInt ≤ lim58 then
      searchSplitU64
        (evalMomU64 (Int64.ofInt tI1, Int64.ofInt tI2) (Int64.ofInt t2I1, Int64.ofInt t2I2)
          (Int64.ofInt lin1, Int64.ofInt lin2) (Int64.ofInt quad1, Int64.ofInt quad2)
          (Int64.ofInt e2_1, Int64.ofInt e2_2))
        (UInt64.ofNat sLo54N) (UInt64.ofNat sHi54N) (Int64.ofInt thInt) fuel 1000
    else
      searchSplit (evalMom (tI1, tI2) (t2I1, t2I2) (lin1, lin2) (quad1, quad2) (e2_1, e2_2))
        ⟨⟨sLoN, sLoD⟩, ⟨sHiN, sHiD⟩⟩ ampMul capRhs fuel 1000
  else
    searchSplit (evalMom (tI1, tI2) (t2I1, t2I2) (lin1, lin2) (quad1, quad2) (e2_1, e2_2))
      ⟨⟨sLoN, sLoD⟩, ⟨sHiN, sHiD⟩⟩ ampMul capRhs fuel 1000

@[noinline] def findCovSplit
    (tI1 tI2 t2me1 t2me2 lin1 lin2 quad1 quad2 ecc1 ecc2 e1Lo ampMul remRhs sLoN : Int)
    (sLoD : Nat) (sHiN : Int) (sHiD : Nat) (fuel : Nat) : Array Int :=
  if 0 < sLoN && 0 < sLoD && 0 < sHiD && sHiN ≤ 2 * (sHiD : Int) && 0 < ampMul &&
      fits54 tI1 && fits54 tI2 && fits54 t2me1 && fits54 t2me2 &&
      fits54 lin1 && fits54 lin2 && fits54 quad1 && fits54 quad2 &&
      fits54 ecc1 && fits54 ecc2 && fits54 e1Lo then
    let sLo54N := (sLoN.toNat * TrigFast.S54N) / sLoD
    let sHi54N := min (2 * TrigFast.S54N) ((sHiN.toNat * TrigFast.S54N + sHiD - 1) / sHiD)
    let thInt := Int.fdiv remRhs ampMul
    let lim58 : Int := 288230376151711744
    if (1 <<< 48) ≤ sLo54N && sLo54N ≤ sHi54N && (0 - lim58) ≤ thInt && thInt ≤ lim58 then
      searchSplitU64
        (evalCovU64 (Int64.ofInt tI1, Int64.ofInt tI2) (Int64.ofInt t2me1, Int64.ofInt t2me2)
          (Int64.ofInt lin1, Int64.ofInt lin2) (Int64.ofInt quad1, Int64.ofInt quad2)
          (Int64.ofInt ecc1, Int64.ofInt ecc2) (Int64.ofInt e1Lo))
        (UInt64.ofNat sLo54N) (UInt64.ofNat sHi54N) (Int64.ofInt thInt) fuel 1000
    else
      searchSplit (evalCov (tI1, tI2) (t2me1, t2me2) (lin1, lin2) (quad1, quad2) (ecc1, ecc2) e1Lo)
        ⟨⟨sLoN, sLoD⟩, ⟨sHiN, sHiD⟩⟩ ampMul remRhs fuel 1000
  else
    searchSplit (evalCov (tI1, tI2) (t2me1, t2me2) (lin1, lin2) (quad1, quad2) (ecc1, ecc2) e1Lo)
      ⟨⟨sLoN, sLoD⟩, ⟨sHiN, sHiD⟩⟩ ampMul remRhs fuel 1000

end CertOracle

/-! ### 16. Compiled `OuterGate` (`SingleOuter.ranges`) interval bisection kernel -/

namespace OuterGate

@[inline] def mulBoundsRaw (a b : Bounds) : Bounds :=
  let p1 := Q.mulRaw a.lo b.lo
  let p2 := Q.mulRaw a.lo b.hi
  let p3 := Q.mulRaw a.hi b.lo
  let p4 := Q.mulRaw a.hi b.hi
  ⟨Q.min (Q.min p1 p2) (Q.min p3 p4), Q.max (Q.max p1 p2) (Q.max p3 p4)⟩

@[inline] def addBoundsRaw (a b : Bounds) : Bounds :=
  ⟨Q.addRaw a.lo b.lo, Q.addRaw a.hi b.hi⟩

@[inline] def peakQ (I : Bounds) : Q :=
  let three : Q := ⟨3, 1⟩
  let four : Q := ⟨4, 1⟩
  if Q.le I.hi three then Q.max Q.zero I.hi
  else if Q.le three I.lo then Q.min four I.lo
  else three

@[inline] def upperRootQ (q : Q) : Q :=
  Q.add (Trig.lowerRoot q) Interval.invRootScale

@[inline] def leafQ (cost : Q) (ticks : Array Q) (pts : Array (Q × Q × Q))
    (jump : Bool) (abDiff ab2 : Bounds) (abHalf : Q) (baseSafe : Bool)
    (angSum needQ : Q) (l h : Nat) : Bool :=
  let tl := ticks.getD l Q.zero
  if !jump && Q.lt angSum tl then true
  else
    let pl := pts.getD l (Q.zero, Q.zero, Q.zero)
    let ph := pts.getD h (Q.zero, Q.zero, Q.zero)
    let z := addBoundsRaw abDiff (mulBoundsRaw ab2 ⟨Q.subRaw Q.one pl.2.1, Q.subRaw Q.one ph.2.2⟩)
    if Q.lt ⟨4, 1⟩ z.lo then true
    else if !baseSafe then false
    else
      let pk := peakQ z
      let u1 := upperRootQ pk
      if !(Q.le Q.zero u1 && Q.le pk (Q.sqRaw u1)) then false
      else
        let q2 := Q.subRaw (Q.mulRaw ⟨4, 1⟩ pk) (Q.sqRaw pk)
        let u2 := upperRootQ q2
        if !(Q.le Q.zero u2 && Q.le q2 (Q.sqRaw u2)) then false
        else
          let th := ticks.getD h Q.zero
          let roof := Q.addRaw (Q.half u1) (Q.div4Raw u2)
          let net := Q.subRaw (Q.subRaw (Q.mulRaw abHalf ph.1) (Q.mulRaw cost th)) roof
          Q.le needQ net

@[noinline] def rangesAuxQ (cost : Q) (ticks : Array Q) (pts : Array (Q × Q × Q))
    (jump : Bool) (abDiff ab2 : Bounds) (abHalf : Q) (baseSafe : Bool)
    (angSum needQ : Q) (l h : Nat) : Nat → Bool
  | 0 => leafQ cost ticks pts jump abDiff ab2 abHalf baseSafe angSum needQ l h
  | d + 1 =>
    leafQ cost ticks pts jump abDiff ab2 abHalf baseSafe angSum needQ l h ||
      (rangesAuxQ cost ticks pts jump abDiff ab2 abHalf baseSafe angSum needQ l ((l + h) / 2) d &&
       rangesAuxQ cost ticks pts jump abDiff ab2 abHalf baseSafe angSum needQ ((l + h) / 2) h d)

end OuterGate

/-! ### 17. Compiled `DomainCycles` bitmask rod-graph & reachability kernel (`FinalDomainBlocks`) -/

namespace DomainCycles

/-- Direct 11-element octal prefix-sum decoder for `FinalGates.Domain.wire`. -/
@[noinline] def wireCuts (word : Nat) : Array Int :=
  let d0 := word &&& 7
  let d1 := (word >>> 3) &&& 7
  let d2 := (word >>> 6) &&& 7
  let d3 := (word >>> 9) &&& 7
  let d4 := (word >>> 12) &&& 7
  let d5 := (word >>> 15) &&& 7
  let d6 := (word >>> 18) &&& 7
  let d7 := (word >>> 21) &&& 7
  let d8 := (word >>> 24) &&& 7
  let d9 := (word >>> 27) &&& 7
  let s1 := d0
  let s2 := s1 + d1
  let s3 := s2 + d2
  let s4 := s3 + d3
  let s5 := s4 + d4
  let s6 := s5 + d5
  let s7 := s6 + d6
  let s8 := s7 + d7
  let s9 := s8 + d8
  let s10 := s9 + d9
  #[0, (s1 : Int), (s2 : Int), (s3 : Int), (s4 : Int), (s5 : Int),
    (s6 : Int), (s7 : Int), (s8 : Int), (s9 : Int), (s10 : Int)]

/-- Build the 85-node symmetric adjacency bitmask array for `WordPatches.rods ⟨k, false, 0, cuts⟩`. -/
@[noinline] def buildAdj (coreFaces : Array Nat) (cuts : Array Int) : Array Nat := Id.run do
  let mut adj : Array Nat := Array.replicate 85 0
  for i in [0:17] do
    let o1 := 17 + i
    let o2 := 17 + (i + 1) % 17
    adj := adj.set! i ((adj.getD i 0) ||| ((1 : Nat) <<< o1) ||| ((1 : Nat) <<< o2))
    adj := adj.set! o1 ((adj.getD o1 0) ||| ((1 : Nat) <<< i))
    adj := adj.set! o2 ((adj.getD o2 0) ||| ((1 : Nat) <<< i))
  let faces := Orbit.faceRowsArr false 0 cuts coreFaces
  for j in [0:39] do
    let m := faces.getD j 0
    let fv := 46 + j
    let mut fMask := adj.getD fv 0
    for u in [0:29] do
      if ((m >>> u) &&& 1) != 0 then
        let uv := 17 + u
        fMask := fMask ||| ((1 : Nat) <<< uv)
        adj := adj.set! uv ((adj.getD uv 0) ||| ((1 : Nat) <<< fv))
    adj := adj.set! fv fMask
  return adj

@[inline] def hasEdge (adj : Array Nat) (u v : Nat) : Bool :=
  u < 85 && v < 85 && (((adj.getD u 0) >>> v) &&& 1) != 0

def checkPathList (adj : Array Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => hasEdge adj u v && checkPathList adj (v :: rest)

def checkPath (adj : Array Nat) (s t : Nat) (p : List Nat) : Bool :=
  match p with
  | [] => false
  | h :: _ => (h == s) && (p.getLast? == some t) && checkPathList adj p

def checkPaths (adj : Array Nat) (ps : Array (Nat × Nat × List Nat)) : Bool := Id.run do
  for (s, t, p) in ps do
    if !checkPath adj s t p then return false
  return true

/-- One step of undirected BFS expansion on the 85-node rod graph bitmask. -/
def spreadMask (adj : Array Nat) (seen : Nat) : Nat := Id.run do
  let mut out := seen
  for u in [0:85] do
    if ((seen >>> u) &&& 1) != 0 then
      out := out ||| adj.getD u 0
  return out

def reachMask (adj : Array Nat) (start : Nat) : Nat → Nat
  | 0 => (1 : Nat) <<< start
  | n + 1 => spreadMask adj (reachMask adj start n)

def checkRawEdge (caps : Array Bool) (adj : Array Nat) (src dst : Nat) (bound : Int) : Bool :=
  if src < 17 && dst < 17 then
    let span := (dst + 17 - src) % 17
    if 1 ≤ span && span ≤ 8 then
      let wrap : Int := if src + span ≥ 17 then 1000000000 else 0
      if span == 1 && 71151000 - wrap ≤ bound then true
      else
        let ok4 := caps.getD (9 * span + 4) false && decide (146205000 - wrap ≤ bound)
        let ok6 := caps.getD (9 * span + 6) false && decide (231570000 - wrap ≤ bound)
        let ok8 := caps.getD (9 * span + 8) false && decide (346988000 - wrap ≤ bound)
        if !ok4 && !ok6 && !ok8 then false
        else
          let r4 := reachMask adj src 4
          if ok4 && (((r4 >>> dst) &&& 1) != 0) then true
          else if !ok6 && !ok8 then false
          else
            let r6 := spreadMask adj (spreadMask adj r4)
            if ok6 && (((r6 >>> dst) &&& 1) != 0) then true
            else if !ok8 then false
            else
              let r8 := spreadMask adj (spreadMask adj r6)
              (((r8 >>> dst) &&& 1) != 0)
    else false
  else false

def checkRadialEdge (radialOk : Array Bool) (adj : Array Nat) (src dst : Nat) (bound : Int) : Bool :=
  if src < 17 && dst < 17 then
    let span := (dst + 17 - src) % 17
    let wrap : Int := if dst < src then 1000000000 else 0
    if radialOk.getD span false && 344117000 - wrap ≤ bound then
      let ab := reachMask adj src 4 &&& reachMask adj dst 4
      if ab == 0 then false
      else Id.run do
        for i in [0:17] do
          if (reachMask adj i 2 &&& ab) != 0 then return true
        return false
    else false
  else false

def checkAnchorFast (caps radialOk : Array Bool) (adj : Array Nat) (src dst : Nat) (bound : Int) : Bool :=
  if src < 17 && dst < 17 then
    let baseOk := ((src + 1) % 17 == dst) &&
      decide (71150021 - (if src == 16 then 1000000000 else 0) ≤ bound)
    if baseOk then true
    else
      let backOk := ((dst + 1) % 17 == src) &&
        decide ((if dst == 16 then 1000000000 else 0) ≤ bound)
      if backOk then true
      else checkRawEdge caps adj src dst bound || checkRadialEdge radialOk adj src dst bound
  else false

/-- Returns `2` if all paths and anchor hops pass via fast checks;
    `1` if all paths pass and only remaining anchor hops need `placements` fallback;
    `0` if any path check fails. -/
@[noinline] def checkRecipeCore (caps radialOk : Array Bool) (coreFaces : Array Nat)
    (cuts : Array Int) (paths : Array (Nat × Nat × List Nat))
    (anchors : Array (Nat × Nat × Int)) : Nat := Id.run do
  let adj := buildAdj coreFaces cuts
  if !checkPaths adj paths then return 0
  for (src, dst, bound) in anchors do
    if !checkAnchorFast caps radialOk adj src dst bound then return 1
  return 2

end DomainCycles

/-! ### 18. Compiled `K11Fast` cert verifiers, `fitFast48`, and `witnessRunIntAux` -/

namespace K11Fast

def scale20Z : Int := (2 ^ 20 : Int)
def scale30Z : Int := (2 ^ 30 : Int)
def scale40Z : Int := (2 ^ 40 : Int)
def scale48Z : Int := (2 ^ 48 : Int)
def scale60Z : Int := (2 ^ 60 : Int)

@[inline] def isub (a b : Int × Int) : Int × Int := (a.1 - b.2, a.2 - b.1)
@[inline] def iadd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

@[inline] def isq (a : Int × Int) : Int × Int :=
  if 0 ≤ a.1 then (a.1 * a.1, a.2 * a.2)
  else if a.2 ≤ 0 then (a.2 * a.2, a.1 * a.1)
  else (0, max (a.1 * a.1) (a.2 * a.2))

@[inline] def imul (a b : Int × Int) : Int × Int :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

@[inline] def isep (a b : Int × Int) : Bool := decide (a.2 < b.1 ∨ b.2 < a.1)

@[inline] def witnessLeafInt (oldB newB : (Int × Int) × (Int × Int))
    (W : (Int × Int) × (Int × Int)) (K : Int × Int) : Bool :=
  if isep (iadd (isq W.1) (isq W.2)) K then true
  else
    let x := iadd (isq (isub W.1 oldB.1)) (isq (isub W.2 oldB.2))
    let y := iadd (isq (isub W.1 newB.1)) (isq (isub W.2 newB.2))
    isep x y || decide (scale40Z < x.1)

@[noinline] def witnessRunIntAux (oldB newB : (Int × Int) × (Int × Int))
    (K : Int × Int) (W : (Int × Int) × (Int × Int)) : Nat → Bool
  | 0 => witnessLeafInt oldB newB W K
  | k + 1 =>
    witnessLeafInt oldB newB W K ||
      if W.1.2 - W.1.1 ≥ W.2.2 - W.2.1 then
        let m := (W.1.1 + W.1.2) / 2
        witnessRunIntAux oldB newB K ((W.1.1, m), W.2) k &&
        witnessRunIntAux oldB newB K ((m, W.1.2), W.2) k
      else
        let m := (W.2.1 + W.2.2) / 2
        witnessRunIntAux oldB newB K (W.1, (W.2.1, m)) k &&
        witnessRunIntAux oldB newB K (W.1, (m, W.2.2)) k

@[noinline] def impossibleTriangleCheck (h : Int × Int)
    (x y : (Int × Int) × (Int × Int)) : Bool :=
  let dx1 := isub x.1 h
  let dy1 := isub y.1 h
  let dhx := iadd (isq dx1) (isq x.2)
  let dhy := iadd (isq dy1) (isq y.2)
  let dxy := iadd (isq (isub x.1 y.1)) (isq (isub x.2 y.2))
  let d := isub (imul dx1 y.2) (imul x.2 dy1)
  let dhx1 := dhx.1
  let dhy1 := dhy.1
  let dxy1 := dxy.1
  let d2 := d.2
  let dsq2 := (isq d).2
  decide (4 * scale40Z < dhx1 ∨ 4 * scale40Z < dhy1 ∨ 4 * scale40Z < dxy1 ∨ d2 < 0 ∨
    dsq2 * (4 * scale40Z) < (dhx1 * dhy1) * dxy1)

@[inline] def cosHi60FromKD (trig256 : Array (Int × Int)) (k : Nat) (d0 : Int) : Int :=
  let S := scale60Z
  let d2 := d0 * d0 / S
  let d3 := d2 * d0 / S
  let d4 := d2 * d2 / S
  let d5 := d4 * d0 / S
  let c4 := S - d2 / 2 + d4 / 24
  let s5 := d0 - d3 / 6 + d5 / 120
  let (cK, sK) := trig256.getD k (0, 0)
  cK * c4 - sK * s5 + 16 * S

@[inline] def acosCheck40Num (trig256 : Array (Int × Int)) (cNum cDen u40 : Int) : Bool :=
  if cDen ≤ cNum then decide (0 ≤ u40)
  else if u40 < 0 || 8 * scale40Z / 5 < u40 then false
  else
    let k := min 405 (((u40 + (2 ^ 31 : Int)) / (2 ^ 32 : Int)).toNat)
    let rem := u40 - (k : Int) * (2 ^ 32 : Int)
    decide (-(2 ^ 31 : Int) ≤ rem ∧ rem ≤ (2 ^ 31 : Int)) &&
    decide (cosHi60FromKD trig256 k (rem * scale20Z) * cDen ≤ cNum * (scale60Z * scale60Z))

inductive BoundCert where
  | leaf (u40 : Int)
  | split (l r : BoundCert)
  deriving Inhabited

def decodeAux (arr : Array Int) (pos : Nat) : Nat → Option (BoundCert × Nat)
  | 0 => none
  | fuel + 1 =>
    if h : pos < arr.size then
      let v := arr[pos]
      if v == -1 then
        match decodeAux arr (pos + 1) fuel with
        | some (l, p1) =>
          match decodeAux arr p1 fuel with
          | some (r, p2) => some (.split l r, p2)
          | none => none
        | none => none
      else some (.leaf v, pos + 1)
    else none

@[noinline] def decodeBoundCert (arr : Array Int) : Option BoundCert :=
  if arr.isEmpty then none
  else match decodeAux arr 0 (arr.size + 1) with
    | some (c, p) => if p == arr.size then some c else none
    | none => none

@[inline] def coverLeaf48Core (tI t2MinusEcc2 linI quadI eccI : Int × Int)
    (e1Lo ampMul remRhs : Int) (S : Bounds) (u40 : Int) : Bool :=
  if 0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : Int) then
    let sI := CertOracle.toIBounds48 S
    let s2I := CertOracle.isq48 sI
    let radI := CertOracle.sqrtPair48 (CertOracle.isub (scale48Z, scale48Z) (CertOracle.idivS 4 s2I))
    let invSI := CertOracle.invRange48 S
    let w0I := (max (-eccI.2) (tI.1 - sI.2), min eccI.2 (tI.2 - sI.1))
    let w1I := CertOracle.isub (CertOracle.idivS 2 (CertOracle.imul48 t2MinusEcc2 invSI)) (CertOracle.idivS 2 sI)
    let pk48 := max (CertOracle.corners48 linI quadI true 0 sI w0I) (CertOracle.corners48 linI quadI false e1Lo sI w1I)
    let m48 := (if 0 ≤ pk48 then radI.2 * pk48 else radI.1 * pk48) / scale48Z + 1
    decide ((u40 * 256 + m48) * ampMul ≤ remRhs)
  else false

@[inline] def momentLeaf48Core (tI t2I linI quadI ecc2I : Int × Int)
    (ampMul capRhs : Int) (S : Bounds) (u40 : Int) : Bool :=
  if 0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : Int) then
    let sI := CertOracle.toIBounds48 S
    let s2I := CertOracle.isq48 sI
    let radI := CertOracle.sqrtPair48 (CertOracle.isub (scale48Z, scale48Z) (CertOracle.idivS 4 s2I))
    let invSI := CertOracle.invRange48 S
    let yLowI := CertOracle.isq48 (CertOracle.isub tI sI)
    let br1 := CertOracle.momentBr48 linI quadI t2I sI s2I invSI yLowI
    let m1 := (CertOracle.imul48 radI br1).2
    let u48 := u40 * 256
    if (u48 + m1) * ampMul ≤ capRhs then
      let br2 := CertOracle.momentBr48 linI quadI t2I sI s2I invSI ecc2I
      let m2 := (CertOracle.imul48 radI br2).2
      decide ((u48 + m2) * ampMul ≤ capRhs)
    else false
  else false

@[noinline] def checkCovCert (trig256 : Array (Int × Int))
    (tI t2MinusEcc2 linI quadI eccI : Int × Int) (e1Lo ampMul remRhs : Int)
    (S : Bounds) : BoundCert → Bool
  | .leaf u40 =>
    0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : Int) &&
    acosCheck40Num trig256 S.lo.num (2 * (S.lo.den : Int)) u40 &&
    coverLeaf48Core tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S u40
  | .split l r =>
    checkCovCert trig256 tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S.leftHalf l &&
    checkCovCert trig256 tI t2MinusEcc2 linI quadI eccI e1Lo ampMul remRhs S.rightHalf r

@[noinline] def checkMomCert (trig256 : Array (Int × Int))
    (tI t2I linI quadI ecc2I : Int × Int) (ampMul capRhs : Int)
    (S : Bounds) : BoundCert → Bool
  | .leaf u40 =>
    0 < S.lo.num && S.hi.num ≤ 2 * (S.hi.den : Int) &&
    acosCheck40Num trig256 S.lo.num (2 * (S.lo.den : Int)) u40 &&
    momentLeaf48Core tI t2I linI quadI ecc2I ampMul capRhs S u40
  | .split l r =>
    checkMomCert trig256 tI t2I linI quadI ecc2I ampMul capRhs S.leftHalf l &&
    checkMomCert trig256 tI t2I linI quadI ecc2I ampMul capRhs S.rightHalf r

structure Form48Raw where
  c : Int
  g0 : Int
  g1 : Int
  g2 : Int
  g3 : Int
  g4 : Int
  e : Int
  deriving Inhabited

@[inline] def Form48Raw.absI (x : Int) : Int := if x < 0 then -x else x

@[inline] def Form48Raw.lowerNum (a : Form48Raw) : Int :=
  a.c - Form48Raw.absI a.g0 - Form48Raw.absI a.g1 - Form48Raw.absI a.g2 -
    Form48Raw.absI a.g3 - Form48Raw.absI a.g4 - a.e

@[inline] def Form48Raw.g (a : Form48Raw) (j : Nat) : Int :=
  match j with
  | 0 => a.g0
  | 1 => a.g1
  | 2 => a.g2
  | 3 => a.g3
  | _ => a.g4

@[inline] def Form48Raw.subComb30 (base f0 f1 f2 f3 f4 : Form48Raw)
    (v0 v1 v2 v3 v4 : Int) : Form48Raw :=
  let S := scale30Z
  let sc := (v0 * f0.c + v1 * f1.c + v2 * f2.c + v3 * f3.c + v4 * f4.c) / S
  let sg0 := (v0 * f0.g0 + v1 * f1.g0 + v2 * f2.g0 + v3 * f3.g0 + v4 * f4.g0) / S
  let sg1 := (v0 * f0.g1 + v1 * f1.g1 + v2 * f2.g1 + v3 * f3.g1 + v4 * f4.g1) / S
  let sg2 := (v0 * f0.g2 + v1 * f1.g2 + v2 * f2.g2 + v3 * f3.g2 + v4 * f4.g2) / S
  let sg3 := (v0 * f0.g3 + v1 * f1.g3 + v2 * f2.g3 + v3 * f3.g3 + v4 * f4.g3) / S
  let sg4 := (v0 * f0.g4 + v1 * f1.g4 + v2 * f2.g4 + v3 * f3.g4 + v4 * f4.g4) / S
  let se := (v0 * f0.e + v1 * f1.e + v2 * f2.e + v3 * f3.e + v4 * f4.e) / S + 1
  ⟨base.c - sc, base.g0 - sg0, base.g1 - sg1, base.g2 - sg2, base.g3 - sg3, base.g4 - sg4, base.e + se + 6⟩

@[inline] def Form48Raw.subSingle30 (a r : Form48Raw) (d : Int) : Form48Raw :=
  let S := scale30Z
  ⟨a.c - (d * r.c) / S, a.g0 - (d * r.g0) / S, a.g1 - (d * r.g1) / S,
   a.g2 - (d * r.g2) / S, a.g3 - (d * r.g3) / S, a.g4 - (d * r.g4) / S,
   a.e + (d * r.e) / S + 7⟩

@[noinline] def fitFast48 (income f0 f1 f2 f3 f4 : Form48Raw) :
    Nat → Int × Int × Int × Int × Int
  | 0 => (0, 0, 0, 0, 0)
  | n + 1 => Id.run do
    let (v0, v1, v2, v3, v4) := fitFast48 income f0 f1 f2 f3 f4 n
    let base := Form48Raw.subComb30 income f0 f1 f2 f3 f4 v0 v1 v2 v3 v4
    let mut bestScore := base.lowerNum
    let mut bv0 := v0
    let mut bv1 := v1
    let mut bv2 := v2
    let mut bv3 := v3
    let mut bv4 := v4
    let fs : Array Form48Raw := #[f0, f1, f2, f3, f4]
    for i in [0:5] do
      let ri := fs.getD i default
      for j in [0:5] do
        let g := ri.g j
        let bg := base.g j
        let delta : Int :=
          if 0 < g && 0 < bg then (bg * scale30Z) / g
          else if g < 0 && bg < 0 then ((-bg) * scale30Z) / (-g)
          else 0
        if 0 < delta then
          let candScore := (base.subSingle30 ri delta).lowerNum
          if bestScore < candScore then
            bestScore := candScore
            bv0 := if i == 0 then v0 + delta else v0
            bv1 := if i == 1 then v1 + delta else v1
            bv2 := if i == 2 then v2 + delta else v2
            bv3 := if i == 3 then v3 + delta else v3
            bv4 := if i == 4 then v4 + delta else v4
    return (bv0, bv1, bv2, bv3, bv4)

end K11Fast


namespace K11FastExt

open K11Fast

/-! ### Part A: Overflow-checked `UInt64`/`Int64` cert verifiers -/

def s48I : Int64 := (1 : Int64) <<< 48
def s48U : UInt64 := (1 : UInt64) <<< 48
def s54U : UInt64 := (1 : UInt64) <<< 54
def lim54U : UInt64 := (1 : UInt64) <<< 54
def lim55I : Int64 := (1 : Int64) <<< 55
def lim55U : UInt64 := (1 : UInt64) <<< 55
def maxU40U : UInt64 := 1759218604441
def lim31I : Int64 := (1 : Int64) <<< 31
def lim58Z : Int := 288230376151711744

@[inline] def ok55 (x : Int64) : Bool :=
  (-lim55I) < x && x < lim55I

@[inline] def okI55 (a : Int64 × Int64) : Bool :=
  ok55 a.1 && ok55 a.2

@[inline] def absU64 (x : Int64) : UInt64 :=
  if x < 0 then (0 - x).toUInt64 else x.toUInt64

@[inline] def mulU48Lo (a b : UInt64) : UInt64 :=
  let aHi := a >>> 24
  let aLo := a &&& 0xffffff
  let bHi := b >>> 24
  let bLo := b &&& 0xffffff
  let mid := aHi * bLo + aLo * bHi + ((aLo * bLo) >>> 24)
  aHi * bHi + (mid >>> 24)

@[inline] def mulU54Lo (a b : UInt64) : UInt64 :=
  let aHi := a >>> 27
  let aLo := a &&& 0x7ffffff
  let bHi := b >>> 27
  let bLo := b &&& 0x7ffffff
  let mid := aHi * bLo + aLo * bHi + ((aLo * bLo) >>> 27)
  aHi * bHi + (mid >>> 27)

@[inline] def mul48Lo64 (x y : Int64) : Int64 :=
  let p := mulU48Lo (absU64 x) (absU64 y)
  if (x < 0) != (y < 0) then -(p + 1).toInt64 else p.toInt64

@[inline] def mul48Hi64 (x y : Int64) : Int64 :=
  let p := mulU48Lo (absU64 x) (absU64 y)
  if (x < 0) != (y < 0) then -(p.toInt64) else (p + 1).toInt64

@[inline] def mul54Lo64 (x y : Int64) : Int64 :=
  let p := mulU54Lo (absU64 x) (absU64 y)
  if (x < 0) != (y < 0) then -(p + 1).toInt64 else p.toInt64

@[inline] def mul54Hi64 (x y : Int64) : Int64 :=
  let p := mulU54Lo (absU64 x) (absU64 y)
  if (x < 0) != (y < 0) then -(p.toInt64) else (p + 1).toInt64

@[inline] def iadd64 (a b : Int64 × Int64) : Int64 × Int64 := (a.1 + b.1, a.2 + b.2)
@[inline] def isub64 (a b : Int64 × Int64) : Int64 × Int64 := (a.1 - b.2, a.2 - b.1)

@[inline] def idiv2_64 (a : Int64 × Int64) : Int64 × Int64 :=
  let lo := if a.1 < 0 then (a.1 - 1) / 2 else a.1 / 2
  let hi := if a.2 < 0 then a.2 / 2 else (a.2 + 1) / 2
  (lo, hi)

@[inline] def idiv4_64 (a : Int64 × Int64) : Int64 × Int64 :=
  let lo := if a.1 < 0 then (a.1 - 3) / 4 else a.1 / 4
  let hi := if a.2 < 0 then a.2 / 4 else (a.2 + 3) / 4
  (lo, hi)

@[inline] def imul48_64 (a b : Int64 × Int64) : Int64 × Int64 :=
  let lo := min (min (mul48Lo64 a.1 b.1) (mul48Lo64 a.1 b.2))
                (min (mul48Lo64 a.2 b.1) (mul48Lo64 a.2 b.2))
  let hi := max (max (mul48Hi64 a.1 b.1) (mul48Hi64 a.1 b.2))
                (max (mul48Hi64 a.2 b.1) (mul48Hi64 a.2 b.2))
  (lo, hi)

@[inline] def isq48_64 (a : Int64 × Int64) : Int64 × Int64 :=
  if 0 ≤ a.1 then (mul48Lo64 a.1 a.1, mul48Hi64 a.2 a.2)
  else if a.2 ≤ 0 then (mul48Lo64 a.2 a.2, mul48Hi64 a.1 a.1)
  else (0, max (mul48Hi64 a.1 a.1) (mul48Hi64 a.2 a.2))

/-- Pure `UInt64`/`Int64` verifier for `Real.arccos (s / 2) ≤ u40 / 2^40`,
given `lo54 / 2^54 ≤ s` and `trig256I54[k] = (cK60 / 64, sK60 / 64)`. -/
@[inline] def acosCheck40U64 (trig256I54 : Array (Int64 × Int64))
    (lo54 u40 : UInt64) : Bool :=
  if 2 * s54U ≤ lo54 then true
  else if maxU40U < u40 then false
  else
    let k := min 405 (((u40 + ((1 : UInt64) <<< 31)) >>> 32).toNat)
    let rem : Int64 := u40.toInt64 - (k.toUInt64.toInt64 <<< 32)
    if (-lim31I) ≤ rem && rem ≤ lim31I then
      let r := absU64 rem
      let r2 := (r * r) >>> 26
      let r3 := ((r2 >>> 4) * r) >>> 36
      let r4 := ((r2 >>> 18) * (r2 >>> 18)) >>> 18
      let c4 : Int64 := (s54U - (r2 >>> 1) + r4 / 24).toInt64
      let s5Mag : UInt64 := (r <<< 14) - r3 / 6
      let s5 : Int64 := if rem < 0 then -s5Mag.toInt64 else s5Mag.toInt64
      let (cK, sK) := trig256I54.getD k (0, 0)
      if ok55 cK && ok55 sK then
        let cosHi : Int64 := mul54Hi64 cK c4 - mul54Lo64 sK s5 + 12
        cosHi ≤ (lo54 >>> 1).toInt64
      else false
    else false

/-- Overflow-checked `momentBr48` upper bound multiplied by `radI`, checked against `u48 + m ≤ thresh`. -/
@[inline] def momentBrCheckU64 (linI quadI t2I sI s2I invSI radI yI : Int64 × Int64)
    (u48 thresh : Int64) : Bool :=
  let num1 := isub64 t2I s2I
  if !okI55 num1 then false else
  let num := isub64 num1 yI
  if !okI55 num then false else
  let prod := imul48_64 num invSI
  if !okI55 prod then false else
  let z := idiv2_64 prod
  if !okI55 z then false else
  let z2 := isq48_64 z
  if !okI55 z2 then false else
  let yHalf := idiv2_64 yI
  let diff := isub64 z2 yHalf
  if !okI55 diff then false else
  let sDiff := imul48_64 sI diff
  if !okI55 sDiff then false else
  let t1 := imul48_64 z linI
  let t2 := imul48_64 sDiff quadI
  if !okI55 t1 || !okI55 t2 then false else
  let br := iadd64 t1 t2
  if !okI55 br then false else
  let m := (imul48_64 radI br).2
  if !ok55 m then false else
  u48 + m ≤ thresh

/-- Overflow-checked `momentLeaf48U64` with verified-oracle `sqrt` and `inv`. -/
@[inline] def momentLeaf48U64 (tI t2I linI quadI ecc2I : Int64 × Int64)
    (thresh : Int64) (lo54 hi54 u40 : UInt64) : Bool :=
  if !(0 < lo54 && lo54 ≤ hi54 && hi54 ≤ 2 * s54U) then false else
  let sI : Int64 × Int64 := ((lo54 >>> 6).toInt64, ((hi54 >>> 6) + 1).toInt64)
  let s2I := isq48_64 sI
  let radIn := isub64 (s48I, s48I) (idiv4_64 s2I)
  -- Verified-oracle sqrt bounds
  let radLoU : UInt64 :=
    if radIn.1 ≤ 0 then 0
    else if s48I ≤ radIn.1 then s48U
    else
      let g := (CertOracle.sqrt48U64 radIn.1).1
      if g ≤ 0 then 0 else g.toUInt64
  let radHiU : UInt64 :=
    if radIn.2 ≤ 0 then 0
    else if s48I ≤ radIn.2 then s48U
    else
      let g := (CertOracle.sqrt48U64 radIn.2).2
      if g ≤ 0 then 0 else g.toUInt64
  let radLoOk : Bool :=
    radLoU == 0 ||
    (radLoU ≤ s48U && 0 < radIn.1 &&
      (if radLoU == s48U then s48I ≤ radIn.1 else mulU48Lo radLoU radLoU + 1 ≤ radIn.1.toUInt64))
  let radHiOk : Bool :=
    if radIn.2 ≤ 0 then radHiU == 0
    else if s48I ≤ radIn.2 then radHiU == s48U
    else radHiU ≤ s48U + 4 && radIn.2.toUInt64 ≤ mulU48Lo radHiU radHiU
  if !(radLoOk && radHiOk) then false else
  -- Verified-oracle inverse bounds
  let invLoRaw := CertOracle.inv48FromS54 hi54
  let invLoU : UInt64 := if 0 < invLoRaw then invLoRaw - 1 else 0
  let invHiU : UInt64 := CertOracle.inv48FromS54 lo54 + 1
  let invOk : Bool :=
    invLoU < lim54U && invHiU < lim54U &&
    (invLoU == 0 || mulU48Lo invLoU hi54 + 1 ≤ s54U) &&
    s54U ≤ mulU48Lo invHiU lo54
  if !invOk then false else
  let radI : Int64 × Int64 := (radLoU.toInt64, radHiU.toInt64)
  let invSI : Int64 × Int64 := (invLoU.toInt64, invHiU.toInt64)
  let ts := isub64 tI sI
  if !okI55 ts then false else
  let yLowI := isq48_64 ts
  if !okI55 yLowI then false else
  let u48 : Int64 := (u40 <<< 8).toInt64
  momentBrCheckU64 linI quadI t2I sI s2I invSI radI yLowI u48 thresh &&
  momentBrCheckU64 linI quadI t2I sI s2I invSI radI ecc2I u48 thresh

/-- Overflow-checked single corner bound `polyCorner48`, returning `(ok, val)`. -/
@[inline] def polyCorner48U64 (linI quadI : Int64 × Int64) (kHalf : Bool)
    (eLo sPt wPt : Int64) : Bool × Int64 :=
  if !ok55 wPt then (false, 0) else
  let tLin := if 0 ≤ wPt then mul48Hi64 linI.2 wPt else mul48Hi64 linI.1 wPt
  let w2 := mul48Hi64 wPt wPt
  if !ok55 tLin || !ok55 w2 then (false, 0) else
  let w2Hi := if kHalf then (if w2 < 0 then w2 / 2 else (w2 + 1) / 2) else w2
  let f := w2Hi - eLo
  if !ok55 f then (false, 0) else
  let qs := if 0 ≤ f then mul48Hi64 quadI.2 sPt else mul48Lo64 quadI.1 sPt
  if !ok55 qs then (false, 0) else
  let tQuad := mul48Hi64 qs f
  if !ok55 tQuad then (false, 0) else
  let res := tLin + tQuad
  (ok55 res, res)

/-- Overflow-checked 4-corner maximum, returning `(ok, maxVal)`. -/
@[inline] def corners48U64 (linI quadI : Int64 × Int64) (kHalf : Bool)
    (eLo : Int64) (sI wI : Int64 × Int64) : Bool × Int64 :=
  let (ok1, v1) := polyCorner48U64 linI quadI kHalf eLo sI.1 wI.1
  let (ok2, v2) := polyCorner48U64 linI quadI kHalf eLo sI.2 wI.1
  let (ok3, v3) := polyCorner48U64 linI quadI kHalf eLo sI.1 wI.2
  let (ok4, v4) := polyCorner48U64 linI quadI kHalf eLo sI.2 wI.2
  (ok1 && ok2 && ok3 && ok4, max (max v1 v2) (max v3 v4))

/-- Overflow-checked `coverLeaf48U64` with verified-oracle `sqrt` and `inv`. -/
@[inline] def coverLeaf48U64 (tI t2me linI quadI eccI : Int64 × Int64)
    (e1Lo thresh : Int64) (lo54 hi54 u40 : UInt64) : Bool :=
  if !(0 < lo54 && lo54 ≤ hi54 && hi54 ≤ 2 * s54U) then false else
  let sI : Int64 × Int64 := ((lo54 >>> 6).toInt64, ((hi54 >>> 6) + 1).toInt64)
  let s2I := isq48_64 sI
  let radIn := isub64 (s48I, s48I) (idiv4_64 s2I)
  let radLoU : UInt64 :=
    if radIn.1 ≤ 0 then 0
    else if s48I ≤ radIn.1 then s48U
    else
      let g := (CertOracle.sqrt48U64 radIn.1).1
      if g ≤ 0 then 0 else g.toUInt64
  let radHiU : UInt64 :=
    if radIn.2 ≤ 0 then 0
    else if s48I ≤ radIn.2 then s48U
    else
      let g := (CertOracle.sqrt48U64 radIn.2).2
      if g ≤ 0 then 0 else g.toUInt64
  let radLoOk : Bool :=
    radLoU == 0 ||
    (radLoU ≤ s48U && 0 < radIn.1 &&
      (if radLoU == s48U then s48I ≤ radIn.1 else mulU48Lo radLoU radLoU + 1 ≤ radIn.1.toUInt64))
  let radHiOk : Bool :=
    if radIn.2 ≤ 0 then radHiU == 0
    else if s48I ≤ radIn.2 then radHiU == s48U
    else radHiU ≤ s48U + 4 && radIn.2.toUInt64 ≤ mulU48Lo radHiU radHiU
  if !(radLoOk && radHiOk) then false else
  let invLoRaw := CertOracle.inv48FromS54 hi54
  let invLoU : UInt64 := if 0 < invLoRaw then invLoRaw - 1 else 0
  let invHiU : UInt64 := CertOracle.inv48FromS54 lo54 + 1
  let invOk : Bool :=
    invLoU < lim54U && invHiU < lim54U &&
    (invLoU == 0 || mulU48Lo invLoU hi54 + 1 ≤ s54U) &&
    s54U ≤ mulU48Lo invHiU lo54
  if !invOk then false else
  let radI : Int64 × Int64 := (radLoU.toInt64, radHiU.toInt64)
  let invSI : Int64 × Int64 := (invLoU.toInt64, invHiU.toInt64)
  let w0I : Int64 × Int64 := (max (-eccI.2) (tI.1 - sI.2), min eccI.2 (tI.2 - sI.1))
  if !okI55 w0I then false else
  let t2meInv := imul48_64 t2me invSI
  if !okI55 t2meInv then false else
  let w1I := isub64 (idiv2_64 t2meInv) (idiv2_64 sI)
  if !okI55 w1I then false else
  let (okC0, c0) := corners48U64 linI quadI true 0 sI w0I
  let (okC1, c1) := corners48U64 linI quadI false e1Lo sI w1I
  if !(okC0 && okC1) then false else
  let pk48 := max c0 c1
  if !ok55 pk48 then false else
  let m48 := if 0 ≤ pk48 then mul48Hi64 radI.2 pk48 else mul48Hi64 radI.1 pk48
  if !ok55 m48 then false else
  let u48 : Int64 := (u40 <<< 8).toInt64
  u48 + m48 ≤ thresh

@[noinline] def checkMomCertU64Aux (trig256I54 : Array (Int64 × Int64))
    (tI t2I linI quadI ecc2I : Int64 × Int64) (thresh : Int64)
    (lo54 hi54 : UInt64) : BoundCert → Bool
  | .leaf u40Z =>
    if 0 ≤ u40Z && u40Z ≤ (maxU40U.toNat : Int) then
      let u40 := UInt64.ofNat u40Z.toNat
      acosCheck40U64 trig256I54 lo54 u40 &&
      momentLeaf48U64 tI t2I linI quadI ecc2I thresh lo54 hi54 u40
    else false
  | .split l r =>
    let mid := (lo54 + hi54) >>> 1
    let lHi := if mid < hi54 then mid + 1 else hi54
    checkMomCertU64Aux trig256I54 tI t2I linI quadI ecc2I thresh lo54 lHi l &&
    checkMomCertU64Aux trig256I54 tI t2I linI quadI ecc2I thresh mid hi54 r

/-- Top-level overflow-checked `UInt64`/`Int64` moment cert verifier. -/
@[noinline] def checkMomCertU64 (trig256I54 : Array (Int64 × Int64))
    (tI t2I linI quadI ecc2I : Int × Int) (ampMul capRhs : Int)
    (sLoN : Int) (sLoD : Nat) (sHiN : Int) (sHiD : Nat) (cert : BoundCert) : Bool :=
  if !(0 < sLoN && 0 < sLoD && 0 < sHiD && sHiN ≤ 2 * (sHiD : Int) && 0 < ampMul) then false
  else
    let threshZ := Int.fdiv capRhs ampMul
    let lim55Z : Int := (lim55I.toInt)
    let fitsI (p : Int × Int) : Bool :=
      (-lim55Z) < p.1 && p.1 < lim55Z && (-lim55Z) < p.2 && p.2 < lim55Z
    if !(fitsI tI && fitsI t2I && fitsI linI && fitsI quadI && fitsI ecc2I &&
         (-lim58Z) ≤ threshZ && threshZ ≤ lim58Z) then false
    else
      let sLo54N := (sLoN.toNat * TrigFast.S54N) / sLoD
      let sHi54N := min (2 * TrigFast.S54N) ((sHiN.toNat * TrigFast.S54N + sHiD - 1) / sHiD)
      if !(0 < sLo54N && sLo54N ≤ sHi54N && sHi54N ≤ 2 * TrigFast.S54N) then false
      else
        checkMomCertU64Aux trig256I54
          (Int64.ofInt tI.1, Int64.ofInt tI.2)
          (Int64.ofInt t2I.1, Int64.ofInt t2I.2)
          (Int64.ofInt linI.1, Int64.ofInt linI.2)
          (Int64.ofInt quadI.1, Int64.ofInt quadI.2)
          (Int64.ofInt ecc2I.1, Int64.ofInt ecc2I.2)
          (Int64.ofInt threshZ)
          (UInt64.ofNat sLo54N) (UInt64.ofNat sHi54N) cert

@[noinline] def checkCovCertU64Aux (trig256I54 : Array (Int64 × Int64))
    (tI t2me linI quadI eccI : Int64 × Int64) (e1Lo thresh : Int64)
    (lo54 hi54 : UInt64) : BoundCert → Bool
  | .leaf u40Z =>
    if 0 ≤ u40Z && u40Z ≤ (maxU40U.toNat : Int) then
      let u40 := UInt64.ofNat u40Z.toNat
      acosCheck40U64 trig256I54 lo54 u40 &&
      coverLeaf48U64 tI t2me linI quadI eccI e1Lo thresh lo54 hi54 u40
    else false
  | .split l r =>
    let mid := (lo54 + hi54) >>> 1
    let lHi := if mid < hi54 then mid + 1 else hi54
    checkCovCertU64Aux trig256I54 tI t2me linI quadI eccI e1Lo thresh lo54 lHi l &&
    checkCovCertU64Aux trig256I54 tI t2me linI quadI eccI e1Lo thresh mid hi54 r

/-- Top-level overflow-checked `UInt64`/`Int64` cover cert verifier. -/
@[noinline] def checkCovCertU64 (trig256I54 : Array (Int64 × Int64))
    (tI t2me linI quadI eccI : Int × Int) (e1Lo ampMul remRhs : Int)
    (sLoN : Int) (sLoD : Nat) (sHiN : Int) (sHiD : Nat) (cert : BoundCert) : Bool :=
  if !(0 < sLoN && 0 < sLoD && 0 < sHiD && sHiN ≤ 2 * (sHiD : Int) && 0 < ampMul && 0 ≤ quadI.1) then false
  else
    let threshZ := Int.fdiv remRhs ampMul
    let lim55Z : Int := (lim55I.toInt)
    let fitsI (p : Int × Int) : Bool :=
      (-lim55Z) < p.1 && p.1 < lim55Z && (-lim55Z) < p.2 && p.2 < lim55Z
    if !(fitsI tI && fitsI t2me && fitsI linI && fitsI quadI && fitsI eccI &&
         (-lim55Z) < e1Lo && e1Lo < lim55Z &&
         (-lim58Z) ≤ threshZ && threshZ ≤ lim58Z) then false
    else
      let sLo54N := (sLoN.toNat * TrigFast.S54N) / sLoD
      let sHi54N := min (2 * TrigFast.S54N) ((sHiN.toNat * TrigFast.S54N + sHiD - 1) / sHiD)
      if !(0 < sLo54N && sLo54N ≤ sHi54N && sHi54N ≤ 2 * TrigFast.S54N) then false
      else
        checkCovCertU64Aux trig256I54
          (Int64.ofInt tI.1, Int64.ofInt tI.2)
          (Int64.ofInt t2me.1, Int64.ofInt t2me.2)
          (Int64.ofInt linI.1, Int64.ofInt linI.2)
          (Int64.ofInt quadI.1, Int64.ofInt quadI.2)
          (Int64.ofInt eccI.1, Int64.ofInt eccI.2)
          (Int64.ofInt e1Lo)
          (Int64.ofInt threshZ)
          (UInt64.ofNat sLo54N) (UInt64.ofNat sHi54N) cert

/-! ### Part B: Compiled pure-`Init` versions of the 6 IR-interpreted `FastEval` hot functions -/

/-! #### B1. `passes15` (`Region15Raw`, `clip15`, `projectRows15`, `passes15`) -/

def scale15Z : Int := 32768

structure Region15Raw where
  lo0 : Int
  lo1 : Int
  lo2 : Int
  lo3 : Int
  lo4 : Int
  hi0 : Int
  hi1 : Int
  hi2 : Int
  hi3 : Int
  hi4 : Int
  deriving BEq, DecidableEq, Inhabited

@[inline] def termMax15 (g lo hi : Int) : Int :=
  if 0 ≤ g then g * hi else g * lo

@[inline] def clip15 (f : Form48Raw) (b : Region15Raw) : Region15Raw :=
  let t0 := termMax15 f.g0 b.lo0 b.hi0
  let t1 := termMax15 f.g1 b.lo1 b.hi1
  let t2 := termMax15 f.g2 b.lo2 b.hi2
  let t3 := termMax15 f.g3 b.lo3 b.hi3
  let t4 := termMax15 f.g4 b.lo4 b.hi4
  let ce := (f.c + f.e) * scale15Z
  let rhs0 := -(ce + t1 + t2 + t3 + t4)
  let rhs1 := -(ce + t0 + t2 + t3 + t4)
  let rhs2 := -(ce + t0 + t1 + t3 + t4)
  let rhs3 := -(ce + t0 + t1 + t2 + t4)
  let rhs4 := -(ce + t0 + t1 + t2 + t3)
  let lo0 := if 0 < f.g0 then max b.lo0 (rhs0 / f.g0) else b.lo0
  let lo1 := if 0 < f.g1 then max b.lo1 (rhs1 / f.g1) else b.lo1
  let lo2 := if 0 < f.g2 then max b.lo2 (rhs2 / f.g2) else b.lo2
  let lo3 := if 0 < f.g3 then max b.lo3 (rhs3 / f.g3) else b.lo3
  let lo4 := if 0 < f.g4 then max b.lo4 (rhs4 / f.g4) else b.lo4
  let hi0 := if f.g0 < 0 then min b.hi0 (-(rhs0 / (-f.g0))) else b.hi0
  let hi1 := if f.g1 < 0 then min b.hi1 (-(rhs1 / (-f.g1))) else b.hi1
  let hi2 := if f.g2 < 0 then min b.hi2 (-(rhs2 / (-f.g2))) else b.hi2
  let hi3 := if f.g3 < 0 then min b.hi3 (-(rhs3 / (-f.g3))) else b.hi3
  let hi4 := if f.g4 < 0 then min b.hi4 (-(rhs4 / (-f.g4))) else b.hi4
  ⟨lo0, lo1, lo2, lo3, lo4, hi0, hi1, hi2, hi3, hi4⟩

def projectRows15 (cs : List Form48Raw) (b : Region15Raw) : Region15Raw :=
  cs.foldl (fun acc f => clip15 f acc) b

@[noinline] def passes15 (cs : List Form48Raw) (b : Region15Raw) : Nat → Region15Raw
  | 0 => b
  | n + 1 => passes15 cs (projectRows15 cs b) n

/-! #### B2. `cosSin48FastQ`, `trigPair48Q`, and `polar20Int` -/

def scale48Nat : Nat := 2 ^ 48
def scale60Nat : Nat := 2 ^ 60
def d72Z : Int := (2 ^ 72 : Int)

@[inline] def lineQ (B : Bounds) : Q :=
  Q.half (Q.addRaw B.lo B.hi)

@[inline] def widthQ (B : Bounds) : Q :=
  Q.half (Q.subRaw B.hi B.lo)

@[inline] def toIBoundsQ (S : Int) (B : Bounds) : Int × Int :=
  (B.lo.num * S / (B.lo.den : Int), B.hi.num * S / (B.hi.den : Int) + 1)

@[inline] def ptIBounds48Q (q : Q) : Int × Int :=
  let v := q.num * scale48Z / (q.den : Int)
  (v, v + 1)

@[inline] def chord60Q (cosine : Bool) (x : Q) : Bounds :=
  if Q.le (Q.abs x) ⟨7, 1⟩ then
    let (_, s, d) := Trig.integerTaylor (!cosine) x.num x.den 24
    let q := s * scale60Z / d
    ⟨⟨q - 1, scale60Nat⟩, ⟨q + 2, scale60Nat⟩⟩
  else ⟨⟨-1, 1⟩, ⟨1, 1⟩⟩

@[noinline] def cosSin48FastQ (trig256 : Array (Int × Int)) (x : Q) : Bounds × Bounds :=
  let u := Q.abs x
  if Q.le u ⟨8, 5⟩ then
    let S := scale60Z
    let k := min 405 (((2 * u.num * 256 + (u.den : Int)) / (2 * (u.den : Int))).toNat)
    let δ := Q.subRaw u ⟨(k : Int), 256⟩
    if Q.le ⟨-1, 512⟩ δ && Q.le δ ⟨1, 512⟩ then
      let d0 : Int := δ.num * S / (δ.den : Int)
      let d2 := d0 * d0 / S
      let d3 := d2 * d0 / S
      let d4 := d2 * d2 / S
      let d5 := d4 * d0 / S
      let c4 := S - d2 / 2 + d4 / 24
      let s5 := d0 - d3 / 6 + d5 / 120
      let (cK, sK) := trig256.getD k (0, 0)
      let qc : Int := (cK * c4 - sK * s5) / d72Z
      let qs : Int := (sK * c4 + cK * s5) / d72Z
      let cosB : Bounds := ⟨⟨qc - 1, scale48Nat⟩, ⟨qc + 2, scale48Nat⟩⟩
      let sinPos : Bounds := ⟨⟨qs - 1, scale48Nat⟩, ⟨qs + 2, scale48Nat⟩⟩
      let sinB : Bounds := if x.num < 0 then ⟨Q.neg sinPos.hi, Q.neg sinPos.lo⟩ else sinPos
      (cosB, sinB)
    else (chord60Q true x, chord60Q false x)
  else (chord60Q true x, chord60Q false x)

@[inline] def trigPair48Q (trig256 : Array (Int × Int)) (B : Bounds) : Bounds × Bounds :=
  let (c, s) := cosSin48FastQ trig256 (lineQ B)
  let w := widthQ B
  (⟨Q.subRaw c.lo w, Q.addRaw c.hi w⟩, ⟨Q.subRaw s.lo w, Q.addRaw s.hi w⟩)

@[noinline] def polar20Int (trig256 : Array (Int × Int)) (R A : Bounds) : (Int × Int) × (Int × Int) :=
  let rI := toIBoundsQ scale20Z R
  let cs := trigPair48Q trig256 A
  (CertOracle.idivS scale20Z (imul rI (toIBoundsQ scale20Z cs.1)),
   CertOracle.idivS scale20Z (imul rI (toIBoundsQ scale20Z cs.2)))

/-! #### B3. `bisectorRejectFast` -/

@[inline] def addBoundsRaw (a b : Bounds) : Bounds :=
  ⟨Q.addRaw a.lo b.lo, Q.addRaw a.hi b.hi⟩

@[inline] def subBoundsRaw (a b : Bounds) : Bounds :=
  ⟨Q.subRaw a.lo b.hi, Q.subRaw a.hi b.lo⟩

@[inline] def mulBoundsRaw (a b : Bounds) : Bounds :=
  let p1 := Q.mulRaw a.lo b.lo
  let p2 := Q.mulRaw a.lo b.hi
  let p3 := Q.mulRaw a.hi b.lo
  let p4 := Q.mulRaw a.hi b.hi
  ⟨Q.min (Q.min p1 p2) (Q.min p3 p4), Q.max (Q.max p1 p2) (Q.max p3 p4)⟩

@[inline] def scaleBoundsRaw (a : Bounds) (q : Q) : Bounds :=
  mulBoundsRaw a ⟨q, q⟩

@[inline] def squareBoundsRaw (a : Bounds) : Bounds :=
  let s := mulBoundsRaw a a
  ⟨Q.max Q.zero s.lo, s.hi⟩

@[noinline] def bisectorRejectFast (trig256 : Array (Int × Int))
    (oldB newB angleOldB angleNewB K : Bounds) : Bool :=
  let ag := subBoundsRaw angleNewB angleOldB
  let prod := mulBoundsRaw oldB newB
  let cs := trigPair48Q trig256 ag
  let c := cs.1
  let s := cs.2
  let d := addBoundsRaw (squareBoundsRaw (subBoundsRaw oldB newB))
    (scaleBoundsRaw (mulBoundsRaw prod (subBoundsRaw ⟨Q.one, Q.one⟩ c)) ⟨2, 1⟩)
  let l := Q.max Q.zero d.lo
  let h := Q.min ⟨4, 1⟩ d.hi
  let j := squareBoundsRaw (mulBoundsRaw prod s)
  let q := mulBoundsRaw prod c
  let g := Q.subRaw (Q.subRaw K.lo Q.one) q.hi
  let u := Q.subRaw (Q.addRaw Q.one q.lo) K.hi
  let fourMinusL := Q.subRaw ⟨4, 1⟩ l
  let diffSq := squareBoundsRaw (subBoundsRaw (squareBoundsRaw oldB) (squareBoundsRaw newB))
  (Q.lt Q.zero g && Q.lt (Q.mulRaw fourMinusL j.hi) (Q.mulRaw l (Q.sqRaw g))) ||
  Q.lt (Q.mulRaw (Q.mulRaw ⟨4, 1⟩ K.hi) h) diffSq.lo ||
  (Q.le (Q.mulRaw h fourMinusL) (Q.mulRaw ⟨4, 1⟩ j.lo) &&
   Q.lt Q.zero u &&
   Q.lt (Q.mulRaw fourMinusL j.hi) (Q.mulRaw l (Q.sqRaw u)))

/-! #### B4 & B5. `potBoxFast30` and `incomeFormFast48` -/

def normalPriceArr : Array Int :=
  #[0, 0, 0, 145862375, 0, 0, 7899401, -16751595, 106263460, 92131091]

def markPriceArr : Array Int :=
  #[-118579940, 451068677, -33401187, -98568717, -308973040, -4180744, -3548400, 81467953, 282277167, 53506432]

def coeff48F : Array (Int × Int) :=
  Array.ofFn fun i : Fin 10 =>
    let v := normalPriceArr[i.val]! * scale48Z / 100000000
    (v, v + 1)

def coeff48T : Array (Int × Int) :=
  Array.ofFn fun i : Fin 10 =>
    let v := (normalPriceArr[i.val]! + markPriceArr[i.val]!) * scale48Z / 100000000
    (v, v + 1)

@[inline] def coeff48 (b : Bool) (i : Nat) : Int × Int :=
  if b then coeff48T.getD i (0, 0) else coeff48F.getD i (0, 0)

@[inline] def ineg (a : Int × Int) : Int × Int := (-a.2, -a.1)
@[inline] def idbl (a : Int × Int) : Int × Int := (2 * a.1, 2 * a.2)

@[inline] def curve48 (b : Bool) (x y z : Int × Int) : Int × Int :=
  iadd (iadd (iadd (iadd (iadd
    (CertOracle.imul48 (CertOracle.isq48 x) (coeff48 b 4))
    (CertOracle.imul48 (CertOracle.isq48 y) (coeff48 b 5)))
    (CertOracle.imul48 (CertOracle.isq48 z) (coeff48 b 6)))
    (CertOracle.imul48 (CertOracle.imul48 x y) (coeff48 b 7)))
    (CertOracle.imul48 (CertOracle.imul48 x z) (coeff48 b 8)))
    (CertOracle.imul48 (CertOracle.imul48 y z) (coeff48 b 9))

@[inline] def poly48 (b : Bool) (x y z : Int × Int) : Int × Int :=
  iadd (iadd (iadd (iadd (coeff48 b 0)
    (CertOracle.imul48 x (coeff48 b 1)))
    (CertOracle.imul48 y (coeff48 b 2)))
    (CertOracle.imul48 z (coeff48 b 3)))
    (curve48 b x y z)

@[inline] def gx48 (b : Bool) (x y z : Int × Int) : Int × Int :=
  iadd (iadd (iadd (coeff48 b 1) (CertOracle.imul48 (idbl x) (coeff48 b 4)))
    (CertOracle.imul48 y (coeff48 b 7))) (CertOracle.imul48 z (coeff48 b 8))

@[inline] def gy48 (b : Bool) (x y z : Int × Int) : Int × Int :=
  iadd (iadd (iadd (coeff48 b 2) (CertOracle.imul48 (idbl y) (coeff48 b 5)))
    (CertOracle.imul48 x (coeff48 b 7))) (CertOracle.imul48 z (coeff48 b 9))

@[inline] def gz48 (b : Bool) (x y z : Int × Int) : Int × Int :=
  iadd (iadd (iadd (coeff48 b 3) (CertOracle.imul48 (idbl z) (coeff48 b 6)))
    (CertOracle.imul48 x (coeff48 b 8))) (CertOracle.imul48 y (coeff48 b 9))

def qMinus3 : Q := ⟨1209, 800⟩
def qMinus1 : Q := ⟨2809, 800⟩
def oneThird : Q := ⟨1, 3⟩
def scaleZ : Q := ⟨100, 61⟩
def costQ (tag : Nat) : Q :=
  match tag with
  | 0 => ⟨257556279, 100000000⟩
  | 1 => ⟨364569130, 100000000⟩
  | _ => ⟨380533087, 100000000⟩
def advQ : Q := ⟨8, 1⟩

/-- Returns `(lo30, hi30)` such that `potBoxFast b S V A = ⟨lo30 / 2^30, hi30 / 2^30⟩`. -/
@[noinline] def potBoxFast30 (b : Bool) (S V A : Bounds) : Int × Int :=
  let xI := toIBoundsQ scale48Z (scaleBoundsRaw (subBoundsRaw S ⟨qMinus3, qMinus3⟩) oneThird)
  let yI := toIBoundsQ scale48Z (subBoundsRaw V ⟨qMinus1, qMinus1⟩)
  let zI := toIBoundsQ scale48Z (scaleBoundsRaw A scaleZ)
  CertOracle.idivS (2 ^ 18 : Int) (poly48 b xI yI zI)

@[inline] def expand48 (b : Bool) (S V A : Bounds) :
    (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) :=
  let x := ptIBounds48Q (Q.mulRaw (Q.subRaw (lineQ S) qMinus3) oneThird)
  let y := ptIBounds48Q (Q.subRaw (lineQ V) qMinus1)
  let z := ptIBounds48Q (Q.mulRaw (lineQ A) scaleZ)
  let wx := ptIBounds48Q (Q.mulRaw (widthQ S) oneThird)
  let wy := ptIBounds48Q (widthQ V)
  let wz := ptIBounds48Q (Q.mulRaw (widthQ A) scaleZ)
  let c0 := poly48 b x y z
  let cx := CertOracle.imul48 (gx48 b x y z) wx
  let cy := CertOracle.imul48 (gy48 b x y z) wy
  let cz := CertOracle.imul48 (gz48 b x y z) wz
  let err := curve48 b (-wx.2, wx.2) (-wy.2, wy.2) (-wz.2, wz.2)
  (c0, cx, cy, cz, err)

@[inline] def packForm48Int (cI g0I g1I g2I g3I g4I : Int × Int) : Form48Raw :=
  let cMid := (cI.1 + cI.2) / 2
  let g0 := (g0I.1 + g0I.2) / 2
  let g1 := (g1I.1 + g1I.2) / 2
  let g2 := (g2I.1 + g2I.2) / 2
  let g3 := (g3I.1 + g3I.2) / 2
  let g4 := (g4I.1 + g4I.2) / 2
  let errZ := (cI.2 - cMid) + (g0I.2 - g0) + (g1I.2 - g1) + (g2I.2 - g2) + (g3I.2 - g3) + (g4I.2 - g4)
  ⟨cMid, g0, g1, g2, g3, g4, errZ⟩

/-- `kindTag`: `0 = ordinary`, `1 = shell`, `2 = jump`. -/
@[noinline] def incomeFormFast48 (kindTag : Nat) (p q : Bool)
    (holdB oldB newB angleOldB angleNewB : Bounds) : Form48Raw :=
  if kindTag == 1 then
    let L := expand48 p oldB holdB angleOldB
    let R := expand48 q newB holdB angleNewB
    let cI := iadd (iadd (ptIBounds48Q (costQ 1)) (isub R.1 L.1)) (isub R.2.2.2.2 L.2.2.2.2)
    packForm48Int cI (isub R.2.2.1 L.2.2.1) (ineg L.2.1) R.2.1 (ineg L.2.2.2.1) R.2.2.2.1
  else
    let L := expand48 p holdB oldB angleOldB
    let R := expand48 p holdB newB angleNewB
    let adj := ptIBounds48Q (Q.subRaw (costQ kindTag) (Q.mulRaw advQ (Q.subRaw (lineQ angleNewB) (lineQ angleOldB))))
    let advU := ptIBounds48Q (Q.mulRaw advQ (widthQ angleOldB))
    let advV := ptIBounds48Q (Q.mulRaw advQ (widthQ angleNewB))
    let cI := iadd (iadd adj (isub R.1 L.1)) (isub R.2.2.2.2 L.2.2.2.2)
    packForm48Int cI (isub R.2.1 L.2.1) (ineg L.2.2.1) R.2.2.1 (isub advU L.2.2.2.1) (isub R.2.2.2.1 advV)

/-! #### B6. `formsFast48` -/

@[inline] def f48AbsG (a : Form48Raw) : Int :=
  (a.g0.natAbs : Int) + (a.g1.natAbs : Int) + (a.g2.natAbs : Int) + (a.g3.natAbs : Int) + (a.g4.natAbs : Int)

@[inline] def f48Rad48 (a : Form48Raw) : Int := f48AbsG a + a.e

@[inline] def f48ValZ (n : Int) : Form48Raw := ⟨n * scale48Z, 0, 0, 0, 0, 0, 0⟩

@[inline] def f48Add (a b : Form48Raw) : Form48Raw :=
  ⟨a.c + b.c, a.g0 + b.g0, a.g1 + b.g1, a.g2 + b.g2, a.g3 + b.g3, a.g4 + b.g4, a.e + b.e⟩

@[inline] def f48Sub (a b : Form48Raw) : Form48Raw :=
  ⟨a.c - b.c, a.g0 - b.g0, a.g1 - b.g1, a.g2 - b.g2, a.g3 - b.g3, a.g4 - b.g4, a.e + b.e⟩

@[inline] def f48TimesZ (k : Int) (a : Form48Raw) : Form48Raw :=
  ⟨k * a.c, k * a.g0, k * a.g1, k * a.g2, k * a.g3, k * a.g4, (k.natAbs : Int) * a.e⟩

@[inline] def f48Prod (a b : Form48Raw) : Form48Raw :=
  let S := scale48Z
  let rem := ((a.c.natAbs : Int) * b.e + (b.c.natAbs : Int) * a.e + f48Rad48 a * f48Rad48 b) / S + 7
  ⟨(a.c * b.c) / S,
   (a.c * b.g0 + b.c * a.g0) / S,
   (a.c * b.g1 + b.c * a.g1) / S,
   (a.c * b.g2 + b.c * a.g2) / S,
   (a.c * b.g3 + b.c * a.g3) / S,
   (a.c * b.g4 + b.c * a.g4) / S,
   rem⟩

@[inline] def input48 (A : Bounds) (idx : Nat) : Form48Raw :=
  let cI := ptIBounds48Q (lineQ A)
  let wI := ptIBounds48Q (widthQ A)
  let cM := (cI.1 + cI.2) / 2
  let wM := (wI.1 + wI.2) / 2
  let err := (cI.2 - cM) + (wI.2 - wM)
  match idx with
  | 0 => ⟨cM, wM, 0, 0, 0, 0, err⟩
  | 1 => ⟨cM, 0, wM, 0, 0, 0, err⟩
  | 2 => ⟨cM, 0, 0, wM, 0, 0, err⟩
  | 3 => ⟨cM, 0, 0, 0, wM, 0, err⟩
  | _ => ⟨cM, 0, 0, 0, 0, wM, err⟩

@[inline] def cosSin48TaylorVals (trig256 : Array (Int × Int)) (k : Nat) (δ48 : Int) : Int × Int :=
  let S := scale60Z
  let d0 := δ48 * (2 ^ 12 : Int)
  let d2 := d0 * d0 / S
  let d3 := d2 * d0 / S
  let d4 := d2 * d2 / S
  let d5 := d4 * d0 / S
  let c4 := S - d2 / 2 + d4 / 24
  let s5 := d0 - d3 / 6 + d5 / 120
  let (cK, sK) := trig256.getD k (0, 0)
  ((cK * c4 - sK * s5) / d72Z, (sK * c4 + cK * s5) / d72Z)

@[inline] def cosSin48Int (trig256 : Array (Int × Int)) (x48 : Int) : (Int × Int) × (Int × Int) :=
  let u48 : Int := (x48.natAbs : Int)
  let k := min 405 ((u48 + (2 ^ 39 : Int)) / (2 ^ 40 : Int)).toNat
  let δ48 := u48 - (k : Int) * (2 ^ 40 : Int)
  if -(2 ^ 39 : Int) ≤ δ48 && δ48 ≤ (2 ^ 39 : Int) then
    let q := cosSin48TaylorVals trig256 k δ48
    let cosB := (q.1 - 1, q.1 + 2)
    let sinPos := (q.2 - 1, q.2 + 2)
    let sinB := if x48 < 0 then ineg sinPos else sinPos
    (cosB, sinB)
  else
    let (cB, sB) := cosSin48FastQ trig256 ⟨x48, scale48Nat⟩
    (toIBoundsQ scale48Z cB, toIBoundsQ scale48Z sB)

@[inline] def mkAngleForm (cMid cw gMid gw : Int) (a : Form48Raw) : Form48Raw :=
  let r48 := f48Rad48 a
  let err := cw + (2 * gw * r48 + 2 * (gMid.natAbs : Int) * a.e + r48 * r48) / (2 * scale48Z) + 6
  ⟨cMid, (gMid * a.g0) / scale48Z, (gMid * a.g1) / scale48Z, (gMid * a.g2) / scale48Z,
    (gMid * a.g3) / scale48Z, (gMid * a.g4) / scale48Z, err⟩

@[inline] def anglePair48Int (trig256 : Array (Int × Int)) (a : Form48Raw) : Form48Raw × Form48Raw :=
  let cs := cosSin48Int trig256 a.c
  let cMid := (cs.1.1 + cs.1.2) / 2
  let cw := cs.1.2 - cMid
  let sMid := (cs.2.1 + cs.2.2) / 2
  let sw := cs.2.2 - sMid
  (mkAngleForm cMid cw (-sMid) sw a, mkAngleForm sMid sw cMid cw a)

@[inline] def sideF48 (x y c : Form48Raw) : Form48Raw :=
  let d := f48Sub x y
  f48Add (f48Prod d d) (f48Prod (f48TimesZ 2 (f48Prod x y)) (f48Sub (f48ValZ 1) c))

@[inline] def crossF48 (h a b U S V T : Form48Raw) : Form48Raw :=
  f48Sub (f48Prod (f48Sub (f48Prod a U) h) (f48Prod b T))
         (f48Prod (f48Sub (f48Prod b V) h) (f48Prod a S))

/-- Compiled `formsFast48` with deduplicated `(U, S)` and `(V, T)` `anglePair48Int` calls. -/
@[noinline] def formsFast48 (trig256 : Array (Int × Int))
    (holdB oldB newB angleOldB angleNewB : Bounds) :
    Form48Raw × Form48Raw × Form48Raw × Form48Raw × Form48Raw :=
  let h := input48 holdB 0
  let a := input48 oldB 1
  let b := input48 newB 2
  let u := input48 angleOldB 3
  let v := input48 angleNewB 4
  let (U, S) := anglePair48Int trig256 u
  let (V, T) := anglePair48Int trig256 v
  let X := sideF48 h a U
  let Y := sideF48 h b V
  let Z := sideF48 a b (anglePair48Int trig256 (f48Sub v u)).1
  let cr := crossF48 h a b U S V T
  (f48Sub (f48ValZ 4) X, f48Sub (f48ValZ 4) Y, f48Sub (f48ValZ 4) Z,
   cr, f48Sub (f48TimesZ 4 (f48Prod cr cr)) (f48Prod (f48Prod X Y) Z))

end K11FastExt

/-! ### Optional companion for `OrbitFanQuotesBank` (`290.7s`) + `OrbitFanQuotesSeamBank` (`316.8s`):
    Compiled 64×64 min-plus matrix composition & charge over `Array Int` (or overflow-checked `Int64`).
    (`FanProduct.compose` and `composeArr` are both 87 ms/call in IR; compiling cuts 939 joins
    from ~82s to < 0.5s!) -/
namespace FanQuotesFast

@[noinline] def compose64Int (A B : Array Int) : Array Int := Id.run do
  let mut out := Array.emptyWithCapacity 4096
  for i in [0:64] do
    let rowA := i * 64
    for k in [0:64] do
      let mut best := A.getD rowA 0 + B.getD k 0
      for j in [1:64] do
        let v := A.getD (rowA + j) 0 + B.getD (j * 64 + k) 0
        if v < best then best := v
      out := out.push best
  return out

@[noinline] def charge64Int (A B : Array Int) : Int := Id.run do
  let mut best := A.getD 0 0 + B.getD 0 0
  for i in [0:64] do
    let rowA := i * 64
    for j in [0:64] do
      let v := A.getD (rowA + j) 0 + B.getD (j * 64 + i) 0
      if v < best then best := v
  return best

end FanQuotesFast

end DiskCovering.N29.Lower.NativeKernel
