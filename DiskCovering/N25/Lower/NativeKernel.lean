module

@[expose] public section

/-!
Pure `Init`-only computational kernel for N25 exterior harmonic and phase
certificates. Compiled into its own precompiled `[[lean_lib]]` (`N25Native`)
with zero `DiskCovering` or `Mathlib` dependencies so `native_decide` executes
native machine code on macOS, Linux, and Windows.
-/

namespace DiskCovering.N25.Classification.NativeKernel

/-! ### Compact base-36 integer decoder -/

private def digitByte (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 122 then some (b.toNat - 97 + 10)
  else none

private def chunkBase : Nat := 131621703842267136 -- 36 ^ 11 < 2 ^ 57

private def parseSmallNat (bytes : ByteArray) (pos stop acc : Nat) : Option Nat :=
  if pos < stop then
    match digitByte (bytes.get! pos) with
    | none => none
    | some d => parseSmallNat bytes (pos + 1) stop (acc * 36 + d)
  else some acc
termination_by stop - pos

private def parseChunksRight (bytes : ByteArray) (start pos : Nat) (acc : Array Nat) :
    Option (Array Nat) :=
  if start < pos then
    let lo := if pos - start ≥ 11 then pos - 11 else start
    match parseSmallNat bytes lo pos 0 with
    | none => none
    | some v => parseChunksRight bytes start lo (acc.push v)
  else some acc
termination_by pos - start
decreasing_by split <;> omega

private def pairUp (base : Nat) (chunks : Array Nat) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i + 1 < chunks.size then
    pairUp base chunks (i + 2) (out.push (chunks[i] + chunks[i + 1] * base))
  else if h' : i < chunks.size then
    out.push chunks[i]
  else out
termination_by chunks.size - i

private def combineChunks : Nat → Nat → Array Nat → Nat
  | 0, _, chunks => chunks.getD 0 0
  | fuel + 1, base, chunks =>
      if chunks.size ≤ 1 then chunks.getD 0 0
      else combineChunks fuel (base * base)
        (pairUp base chunks 0 (Array.mkEmpty ((chunks.size + 1) / 2)))

private def naturalSlice (bytes : ByteArray) (start stop : Nat) : Option Nat :=
  if stop ≤ start then none
  else if stop - start ≤ 11 then parseSmallNat bytes start stop 0
  else do
    let chunks ← parseChunksRight bytes start stop (Array.mkEmpty ((stop - start + 10) / 11))
    return combineChunks chunks.size chunkBase chunks

private def integerSlice (bytes : ByteArray) (start stop : Nat) : Option Int :=
  if stop ≤ start then none
  else if bytes.get! start == 45 then
    (naturalSlice bytes (start + 1) stop).map (fun n => -(n : Int))
  else
    (naturalSlice bytes start stop).map Int.ofNat

private def copyBack (distance : Nat) : Nat → Array Int → Option (Array Int)
  | 0, out => some out
  | count + 1, out => do
      let value ← out[out.size - distance]?
      copyBack distance count (out.push value)

private def findByte (bytes : ByteArray) (target : UInt8) (pos stop : Nat) : Nat :=
  if pos < stop then
    if bytes.get! pos == target then pos
    else findByte bytes target (pos + 1) stop
  else stop
termination_by stop - pos

private theorem findByte_ge (bytes : ByteArray) (target : UInt8) (pos stop : Nat) (h : pos ≤ stop) :
    pos ≤ findByte bytes target pos stop := by
  unfold findByte
  split
  · split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (findByte_ge bytes target (pos + 1) stop (by omega))
  · omega
termination_by stop - pos

private def stepSlice (limit : Nat) (bytes : ByteArray) (start stop : Nat) (out : Array Int) :
    Option (Array Int) := do
  if stop ≤ start then none
  else if bytes.get! start == 64 then
    let comma := findByte bytes 44 (start + 1) stop
    if comma == stop then none
    else
      let distance ← naturalSlice bytes (start + 1) comma
      let count ← naturalSlice bytes (comma + 1) stop
      if distance == 0 || out.size < distance || count == 0 || limit - out.size < count
        then none else copyBack distance count out
  else
    if out.size < limit then return out.push (← integerSlice bytes start stop) else none

private def scanTokens (limit : Nat) (bytes : ByteArray) (start : Nat) (_hstart : start < bytes.size)
    (out : Array Int) : Option (Array Int) :=
  let stop := findByte bytes 32 start bytes.size
  match stepSlice limit bytes start stop out with
  | none => none
  | some out' =>
      if stop < bytes.size then
        if hlast : stop + 1 < bytes.size then
          scanTokens limit bytes (stop + 1) hlast out'
        else none
      else
        if out'.size == limit then some out' else none
termination_by bytes.size - start
decreasing_by
  have hge := findByte_ge bytes 32 start bytes.size (Nat.le_of_lt _hstart)
  omega

@[no_expose] def decodeCompact (limit : Nat) (encoded : String) : Option (Array Int) :=
  let bytes := encoded.toUTF8
  if h : 0 < bytes.size then
    scanTokens limit bytes 0 h (Array.mkEmpty (min limit 65536))
  else
    if limit == 0 then some #[] else none

/-! ### Raw structures and parser for exterior entries -/

structure RawPhasePair where
  arg : Rat
  sinLo : Rat
  sinHi : Rat
  cosLo : Rat
  cosHi : Rat
  lower : Rat
  upper : Rat
  rate : Rat
  base : Rat
  slope : Rat
  quadratic : Rat
  cosLower : Rat
  deriving Inhabited

structure RawTerm where
  weight : Rat
  left : List (Nat × Rat)
  right : List (Nat × Rat)

inductive RawTree where
  | leaf (terms : List RawTerm)
  | split (side : Array Rat) (left right : RawTree)

structure RawEntry where
  stars : Nat
  edges : Nat
  total : Nat
  rods : Array (Nat × Nat)
  price : Array Nat
  phase : Array RawPhasePair
  tree : RawTree

def pairs15 : Array (Nat × Nat) :=
  #[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14),
    (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14),
    (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14),
    (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 14),
    (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14),
    (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14),
    (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14),
    (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8, 14),
    (9, 10), (9, 11), (9, 12), (9, 13), (9, 14),
    (10, 11), (10, 12), (10, 13), (10, 14),
    (11, 12), (11, 13), (11, 14),
    (12, 13), (12, 14),
    (13, 14)]

def pairSpan (j : Nat) : Nat :=
  let p := pairs15[j]!
  p.2 - p.1

private def pairLoInt (j : Nat) : Int :=
  let d := pairSpan j
  max 0 (1000000000 - Int.ofNat (15 - d) * 76867600)

private def pairHiInt (j : Nat) : Int :=
  let d := pairSpan j
  min 1000000000 (Int.ofNat d * 76867600)

private structure Cursor where
  data : Array Int
  offset : Nat := 0

private abbrev Reader (α : Type) := Cursor → Option (α × Cursor)

private def readInt : Reader Int := fun c => do
  return (← c.data[c.offset]?, { c with offset := c.offset + 1 })

private def readNat : Reader Nat := fun c => do
  let (v, next) ← readInt c
  if v < 0 then none else some (v.toNat, next)

private def readManyListAux {α : Type} (read : Reader α) :
    Nat → Cursor → List α → Option (List α × Cursor)
  | 0, c, acc => some (acc.reverse, c)
  | n + 1, c, acc => do
      let (v, c) ← read c
      readManyListAux read n c (v :: acc)

private def readList {α : Type} (read : Reader α) : Reader (List α) := fun c => do
  let (n, c) ← readNat c
  if c.data.size - c.offset < n then none else readManyListAux read n c []

private def readManyArrayAux {α : Type} (read : Reader α) :
    Nat → Cursor → Array α → Option (Array α × Cursor)
  | 0, c, acc => some (acc, c)
  | n + 1, c, acc => do
      let (v, c) ← read c
      readManyArrayAux read n c (acc.push v)

private def readManyArray {α : Type} (read : Reader α) (n : Nat) : Reader (Array α) :=
  fun c => readManyArrayAux read n c (Array.mkEmpty n)

private def readRat : Reader Rat := fun c => do
  let (n, c) ← readInt c
  if n == 0 then return (0, c)
  else
    let (d, c) ← readNat c
    if d == 0 then none else return (Rat.divInt n d, c)

private def readPrice : Reader (Nat × Rat) := fun c => do
  let (tag, c) ← readInt c
  if 0 ≤ tag then
    return ((tag.toNat, 1), c)
  else
    let (q, c) ← readRat c
    return (((-tag - 1).toNat, q), c)

private def readTerm : Reader RawTerm := fun c => do
  let (w, c) ← readRat c
  let (l, c) ← readList readPrice c
  let (r, c) ← readList readPrice c
  return (⟨w, l, r⟩, c)

private def readTreeAux : Nat → Reader RawTree
  | 0, _ => none
  | fuel + 1, c => do
      let (tag, c) ← readNat c
      if tag == 0 then
        let (terms, c) ← readList readTerm c
        return (.leaf terms, c)
      else if tag == 1 then
        let (vec, c) ← readManyArray readRat 15 c
        let (left, c) ← readTreeAux fuel c
        let (right, c) ← readTreeAux fuel c
        return (.split vec left right, c)
      else
        none

private def readTree : Reader RawTree := fun c =>
  readTreeAux (c.data.size - c.offset + 1) c

private def readRod (bound : Nat) : Reader (Nat × Nat) := fun c => do
  let (a, c) ← readNat c
  let (b, c) ← readNat c
  if a < bound && b < bound then return ((a, b), c) else none

private def mkRawCell (t lo hi sl sh cl ch lower k c s h : Int) : RawPhasePair :=
  ⟨Rat.divInt t (10^9), Rat.divInt sl (10^12), Rat.divInt sh (10^12),
   Rat.divInt cl (10^12), Rat.divInt ch (10^12),
   Rat.divInt lo (10^9), Rat.divInt hi (10^9),
   Rat.divInt k (10^13), Rat.divInt c (10^13),
   Rat.divInt s (10^13), Rat.divInt h (10^13), Rat.divInt lower (10^12)⟩

private def readCell (j : Nat) : Reader RawPhasePair := fun c => do
  let (t, c) ← readInt c
  let (sl, c) ← readInt c
  let (cl, c) ← readInt c
  let (dlo, c) ← readInt c
  let (k, c) ← readInt c
  if k == 0 then
    return (mkRawCell t (pairLoInt j) (pairHiInt j) sl (sl + 3) cl (cl + 3) (cl - dlo) 0 0 0 0, c)
  else
    let (cv, c) ← readInt c
    let (sv, c) ← readInt c
    let (hv, c) ← readInt c
    return (mkRawCell t (pairLoInt j) (pairHiInt j) sl (sl + 3) cl (cl + 3) (cl - dlo) k cv sv hv, c)

private def readCellsAux (j : Nat) : Nat → Cursor → Array RawPhasePair →
    Option (Array RawPhasePair × Cursor)
  | 0, c, acc => some (acc, c)
  | rem + 1, c, acc => do
      let (v, c) ← readCell j c
      readCellsAux (j + 1) rem c (acc.push v)

private def readRawEntry : Reader RawEntry := fun c => do
  let (stars, c) ← readNat c
  let (edges, c) ← readNat c
  let (total, c) ← readNat c
  let (rods, c) ← readManyArray (readRod (15 + (25 + stars))) edges c
  let (price, c) ← readManyArray readNat edges c
  let (phase, c) ← readCellsAux 0 105 c (Array.mkEmpty 105)
  let (tree, c) ← readTree c
  return (⟨stars, edges, total, rods, price, phase, tree⟩, c)

@[no_expose] def decodeRawEntries (limit : Nat) (encoded : String) : Option (Array RawEntry) := do
  let values ← decodeCompact limit encoded
  let (n, c) ← readNat ⟨values, 0⟩
  if values.size - c.offset < n then none
  else
    let (rs, c') ← readManyArray readRawEntry n c
    if c'.offset == values.size then some rs else none

/-! ### Helper loops with clean induction structure -/

def allRangeAux (n : Nat) (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allRangeAux n p k && p k

def allRange (n : Nat) (p : Nat → Bool) : Bool := allRangeAux n p n

def all2D (rows cols : Nat) (p : Nat → Nat → Bool) : Bool :=
  allRange rows (fun i => allRange cols (fun j => p i j))

def sumRangeAux (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumRangeAux f k + f k

def sumRange (n : Nat) (f : Nat → Rat) : Rat := sumRangeAux f n

def ratLe (a b : Rat) : Bool := !(Rat.blt b a)

def mkZeroMat (rows cols : Nat) : Array (Array Rat) :=
  Array.replicate rows (Array.replicate cols (0 : Rat))

def addAt (row : Array Rat) (idx : Nat) (delta : Rat) : Array Rat :=
  if h : idx < row.size then row.set idx (row[idx] + delta) else row

def addEdgeLap (L : Array (Array Rat)) (u v : Nat) (w : Rat) : Array (Array Rat) :=
  if u == v then L
  else
    let L1 := if hu : u < L.size then L.set u (addAt (addAt L[u] u w) v (-w)) else L
    if hv : v < L1.size then L1.set v (addAt (addAt L1[v] v w) u (-w)) else L1

def buildLapLoop (edges : Array (Nat × Nat)) (weights : Array Rat) :
    Nat → Array (Array Rat) → Array (Array Rat)
  | 0, L => L
  | k + 1, L =>
      let L' := buildLapLoop edges weights k L
      let e := edges[k]!
      let w := weights[k]!
      addEdgeLap L' e.1 e.2 w

def buildLaplacian (n e : Nat) (edges : Array (Nat × Nat)) (weights : Array Rat) :
    Array (Array Rat) :=
  buildLapLoop edges weights e (mkZeroMat n n)

/-! ### Native harmonic response proposal (producer only) -/

def entryWeights (edges total : Nat) (price : Array Nat) : Array Rat :=
  Array.ofFn (n := edges) fun j => Rat.divInt (Int.ofNat (price[j.val]!)) total

def matCell (t : Array (Array Rat)) (i j : Nat) : Rat :=
  ((t[i]?.getD #[])[j]?).getD 0

private def gaussPivot (rows cols k : Nat) (t : Array (Array Rat)) : Array (Array Rat) :=
  let d := matCell t k k
  if d == 0 then t
  else
    let norm : Array Rat := Array.ofFn (n := cols) fun j =>
      let v := matCell t k j.val
      if v == 0 then 0 else v / d
    Array.ofFn (n := rows) fun i =>
      if i.val == k then norm
      else
        let m := matCell t i.val k
        if m == 0 then t[i.val]?.getD #[]
        else
          let row := t[i.val]?.getD #[]
          Array.ofFn (n := cols) fun j =>
            let nj := norm[j.val]?.getD 0
            let rj := row[j.val]?.getD 0
            if nj == 0 then rj else rj - m * nj

private def faceFirstOrder (centers free : Nat) : List Nat :=
  (List.range free).drop centers ++ (List.range free).take centers

def fullRespAt (resp : Array (Array Rat)) (v j : Nat) : Rat :=
  if v < 15 then (if v == j then 1 else 0)
  else ((resp[v - 15]?.getD #[])[j]?).getD 0

def addOuter15 (G : Array (Array Rat)) (w : Rat) (d : Array Rat) : Array (Array Rat) :=
  Array.ofFn (n := 15) fun i =>
    let di := d[i.val]?.getD 0
    let wdi := w * di
    let row := G[i.val]?.getD (Array.replicate 15 0)
    if wdi == 0 then row
    else Array.ofFn (n := 15) fun j =>
      let dj := d[j.val]?.getD 0
      let cur := row[j.val]?.getD 0
      if dj == 0 then cur else cur + wdi * dj

def buildPhysGramLoop (edges : Array (Nat × Nat)) (weights : Array Rat)
    (resp : Array (Array Rat)) : Nat → Array (Array Rat) → Array (Array Rat)
  | 0, G => G
  | k + 1, G =>
      let G' := buildPhysGramLoop edges weights resp k G
      let e := edges[k]!
      let w := weights[k]!
      if w == 0 then G'
      else
        let d : Array Rat := Array.ofFn (n := 15) fun a =>
          fullRespAt resp e.1 a.val - fullRespAt resp e.2 a.val
        addOuter15 G' w d

def buildPhysGram (e : Nat) (edges : Array (Nat × Nat)) (weights : Array Rat)
    (resp : Array (Array Rat)) : Array (Array Rat) :=
  buildPhysGramLoop edges weights resp e (mkZeroMat 15 15)

@[no_expose] def proposeHarmonic (stars edges total : Nat) (rods : Array (Nat × Nat))
    (price : Array Nat) : Array (Array Rat) × Array Rat :=
  let f := 25 + stars
  let w := entryWeights edges total price
  let L := buildLaplacian (15 + f) edges rods w
  let init : Array (Array Rat) := Array.ofFn (n := f) (fun i =>
    let row := L[15 + i.val]!
    Array.ofFn (n := f + 15) (fun j =>
      if j.val < f then row[15 + j.val]!
      else -(row[j.val - f]!)))
  let elim := (faceFirstOrder 25 f).foldl (fun cur k => gaussPivot f (f + 15) k cur) init
  let resp : Array (Array Rat) := Array.ofFn (n := f) (fun i =>
    let row := elim[i.val]!
    Array.ofFn (n := 15) (fun j => row[f + j.val]!))
  let G := buildPhysGram edges rods w resp
  let coeffs : Array Rat := Array.ofFn (n := 105) (fun p =>
    let pr := pairs15[p.val]!
    Rat.neg (matCell G pr.1 pr.2))
  (resp, coeffs)

/-! ### Native harmonic certificate checker -/

def checkHarmonic (f e : Nat) (edges : Array (Nat × Nat)) (weights : Array Rat)
    (resp : Array (Array Rat)) (coeffs : Array Rat) : Bool :=
  edges.size == e &&
  weights.size == e &&
  coeffs.size == 105 &&
  allRange e (fun k =>
    let pr := edges[k]!
    pr.1 < 15 + f && pr.2 < 15 + f && ratLe 0 weights[k]!) &&
  (sumRange e (fun k => weights[k]!) == 1) &&
  (let L := buildLaplacian (15 + f) e edges weights
   let balanceOk := all2D f 15 (fun i j =>
     let row := L[15 + i]!
     let s := sumRange f (fun k =>
       let lik := row[15 + k]!
       if lik == 0 then 0 else lik * matCell resp k j)
     s + row[j]! == 0)
   if !balanceOk then false
   else
     let physG := buildPhysGram e edges weights resp
     let pairG := buildLaplacian 15 105 pairs15 coeffs
     all2D 15 15 (fun i j => matCell physG i j == matCell pairG i j))

/-! ### Native phase pair checker -/

def piApprox : Rat := Rat.divInt 3141592653589793238465 (10^21)
def piLo : Rat := Rat.divInt 314159265358979323846 (10^20)
def piHi : Rat := Rat.divInt 314159265358979323847 (10^20)
def piSqLo : Rat := min (min (piLo * piLo) (piLo * piHi)) (min (piHi * piLo) (piHi * piHi))
def piSqHi : Rat := max (max (piLo * piLo) (piLo * piHi)) (max (piHi * piLo) (piHi * piHi))

def sinTaylorState (x : Rat) : Nat → Rat × Rat
  | 0 => (x, x)
  | n + 1 =>
      let prev := sinTaylorState x n
      let next := -prev.1 * (x * x) / (Rat.ofInt (Int.ofNat (2 * n + 2)) * Rat.ofInt (Int.ofNat (2 * n + 3)))
      (next, prev.2 + next)

def cosTaylorState (x : Rat) : Nat → Rat × Rat
  | 0 => (1, 1)
  | n + 1 =>
      let prev := cosTaylorState x n
      let next := -prev.1 * (x * x) / (Rat.ofInt (Int.ofNat (2 * n + 1)) * Rat.ofInt (Int.ofNat (2 * n + 2)))
      (next, prev.2 + next)

def turnError (u : Rat) : Rat :=
  u / Rat.ofInt 100000000000000000000 + Rat.divInt 1 1000000000000000000000

def checkSinTurn (u lo hi : Rat) : Bool :=
  let c := (sinTaylorState (2 * piApprox * u) 24).2
  let err := turnError u
  ratLe 0 u && ratLe u 1 && ratLe lo (c - err) && ratLe (c + err) hi

def checkCosTurn (u lo hi : Rat) : Bool :=
  let c := (cosTaylorState (2 * piApprox * u) 24).2
  let err := turnError u
  ratLe 0 u && ratLe u 1 && ratLe lo (c - err) && ratLe (c + err) hi

def mulBounds (aLo aHi bLo bHi : Rat) : Rat × Rat :=
  (min (min (aLo * bLo) (aLo * bHi)) (min (aHi * bLo) (aHi * bHi)),
   max (max (aLo * bLo) (aLo * bHi)) (max (aHi * bLo) (aHi * bHi)))

def scaleBounds (aLo aHi q : Rat) : Rat × Rat := mulBounds aLo aHi q q

def cosineCurvatureCheck (lo hi lower : Rat) : Bool :=
  let half := Rat.divInt 1 2
  ratLe 0 lo && ratLe lo hi && ratLe hi 1 &&
    (if ratLe hi half then checkCosTurn hi lower 2
     else if ratLe half lo then checkCosTurn lo lower 2
     else ratLe lower (-1))

def sampleCheck (p : RawPhasePair) : Bool :=
  checkSinTurn p.arg p.sinLo p.sinHi && checkCosTurn p.arg p.cosLo p.cosHi

def valueLo (k : Rat) (p : RawPhasePair) : Rat :=
  (scaleBounds (1 + (-p.cosHi)) (1 + (-p.cosLo)) (2 * k)).1

def slopeBounds (k : Rat) (p : RawPhasePair) : Rat × Rat :=
  let m := mulBounds piLo piHi p.sinLo p.sinHi
  scaleBounds m.1 m.2 (4 * k)

def tangentPayment (p : RawPhasePair) : Rat :=
  let sb := slopeBounds p.rate p
  (mulBounds (sb.1 + (-p.slope)) (sb.2 + (-p.slope)) (p.lower - p.arg) (p.upper - p.arg)).1

def curvatureLo (p : RawPhasePair) : Rat :=
  (scaleBounds piSqLo piSqHi (4 * p.rate * p.cosLower)).1

def remainderAtLo (p : RawPhasePair) (z : Rat) : Rat :=
  let sc := scaleBounds p.sinLo p.sinHi (z / 3)
  (p.cosLo + (-sc.2)) + (-(z * z / 12))

def phasePairCheck (p : RawPhasePair) (w : Rat) : Bool :=
  let sOk := sampleCheck p
  if !sOk then false
  else
    let common :=
      ratLe 0 p.rate && ratLe p.rate w && ratLe p.lower p.arg && ratLe p.arg p.upper &&
      ratLe p.base (valueLo p.rate p + tangentPayment p) &&
      ratLe p.quadratic (curvatureLo p)
    if !common then false
    else
      if cosineCurvatureCheck p.lower p.upper p.cosLower then true
      else
        let rLo := (scaleBounds piLo piHi (2 * (p.lower - p.arg))).1
        let rHi := (scaleBounds piLo piHi (2 * (p.upper - p.arg))).2
        ratLe p.cosLower (remainderAtLo p rLo) && ratLe p.cosLower (remainderAtLo p rHi)

def capRat : Rat := Rat.divInt 768676 (10^7)

def lowerSpanRat (j : Nat) : Rat :=
  let d := pairSpan j
  max 0 (1 - Rat.ofInt (Int.ofNat (15 - d)) * capRat)

def upperSpanRat (j : Nat) : Rat :=
  let d := pairSpan j
  min 1 (Rat.ofInt (Int.ofNat d) * capRat)

def checkPhases (phase : Array RawPhasePair) (coeffs : Array Rat) : Bool :=
  phase.size == 105 &&
  allRange 105 (fun j =>
    let p := phase[j]!
    phasePairCheck p coeffs[j]! &&
    ratLe p.lower (lowerSpanRat j) &&
    ratLe (upperSpanRat j) p.upper)

/-! ### Native PhaseGram matrix, tree, LDL, and Gram domination checker -/

def floorSquaredRat : Rat :=
  let base := Rat.divInt 23914631173811 (10^14)
  base * base + Rat.divInt 1 (10^7)

def shiftVec (i j : Nat) (arg : Rat) : Array Rat :=
  Array.ofFn (n := 15) fun a =>
    if a.val == 0 then -arg
    else (if a.val == j then (1 : Rat) else 0) - (if a.val == i then (1 : Rat) else 0)

def addPairForm (Q : Array (Array Rat)) (i j : Nat) (p : RawPhasePair) : Array (Array Rat) :=
  let d := shiftVec i j p.arg
  Array.ofFn (n := 15) fun a =>
    let row := Q[a.val]!
    let da := d[a.val]!
    Array.ofFn (n := 15) fun b =>
      let db := d[b.val]!
      let t0 := if a.val == 0 && b.val == 0 then p.base else 0
      let s0 := (if a.val == 0 then db else 0) + (if b.val == 0 then da else 0)
      let t1 := p.slope * (s0 / 2)
      let t2 := p.quadratic * (da * db)
      row[b.val]! + (t0 + (t1 + t2))

def buildPhaseMatrixLoop (phase : Array RawPhasePair) :
    Nat → Array (Array Rat) → Array (Array Rat)
  | 0, Q => Q
  | k + 1, Q =>
      let Q' := buildPhaseMatrixLoop phase k Q
      let pr := pairs15[k]!
      addPairForm Q' pr.1 pr.2 phase[k]!

def buildPhaseMatrix (phase : Array RawPhasePair) : Array (Array Rat) :=
  let Q := buildPhaseMatrixLoop phase 105 (mkZeroMat 15 15)
  Array.ofFn (n := 15) fun a =>
    let row := Q[a.val]!
    Array.ofFn (n := 15) fun b =>
      if a.val == 0 && b.val == 0 then row[0]! - floorSquaredRat else row[b.val]!

def zeroRow15 : Array Rat := Array.replicate 15 (0 : Rat)

def basisRow (a : Nat) : Array Rat :=
  Array.ofFn (n := 15) fun i => if i.val == a then 1 else 0

def angleRow (a : Nat) : Array Rat :=
  if a == 0 then zeroRow15 else basisRow a

def plusRow (u v : Array Rat) : Array Rat :=
  Array.ofFn (n := 15) fun i => u[i.val]! + v[i.val]!

def timesRow (c : Rat) (v : Array Rat) : Array Rat :=
  Array.ofFn (n := 15) fun i => c * v[i.val]!

def minusRow (u v : Array Rat) : Array Rat := plusRow u (timesRow (-1) v)

def gapRow (i : Nat) : Array Rat :=
  plusRow (minusRow (angleRow ((i + 1) % 15)) (angleRow i))
    (if i == 14 then basisRow 0 else zeroRow15)

def initialRows : Array (Array Rat) :=
  Array.ofFn (n := 31) fun j =>
    if j.val == 0 then basisRow 0
    else if j.val ≤ 15 then gapRow (j.val - 1)
    else minusRow (timesRow capRat (basisRow 0)) (gapRow (j.val - 16))

def getRow (R : Array (Array Rat)) (idx : Nat) : Array Rat :=
  if h : idx < R.size then R[idx] else zeroRow15

def combinationRow (R : Array (Array Rat)) : List (Nat × Rat) → Array Rat
  | [] => zeroRow15
  | (i, p) :: rest =>
      let restRow := combinationRow R rest
      let mp := max 0 p
      if mp == 0 then restRow
      else plusRow (timesRow mp (getRow R i)) restRow

def addSymOuter15 (P : Array (Array Rat)) (w : Rat) (a b : Array Rat) : Array (Array Rat) :=
  if w == 0 then P
  else
    Array.ofFn (n := 15) fun i =>
      let row := P[i.val]!
      let ai := a[i.val]!
      let bi := b[i.val]!
      Array.ofFn (n := 15) fun j =>
        row[j.val]! + w * ((ai * b[j.val]! + bi * a[j.val]!) / 2)

def paidMatrix (R : Array (Array Rat)) : List RawTerm → Array (Array Rat)
  | [] => mkZeroMat 15 15
  | t :: ts =>
      let rest := paidMatrix R ts
      let w := max 0 t.weight
      let a := combinationRow R t.left
      let b := combinationRow R t.right
      Array.ofFn (n := 15) fun i =>
        let row := rest[i.val]!
        let ai := a[i.val]!
        let bi := b[i.val]!
        Array.ofFn (n := 15) fun j =>
          w * ((ai * b[j.val]! + bi * a[j.val]!) / 2) + row[j.val]!

def subMat15 (Q P : Array (Array Rat)) : Array (Array Rat) :=
  Array.ofFn (n := 15) fun i =>
    let qRow := Q[i.val]!
    let pRow := P[i.val]!
    Array.ofFn (n := 15) fun j => qRow[j.val]! - pRow[j.val]!

def ldlInitL : Array (Array Rat) :=
  Array.ofFn (n := 15) fun i => Array.ofFn (n := 15) fun j => if i == j then 1 else 0

def ldlStep (A : Array (Array Rat)) (L : Array (Array Rat)) (pivots : Array Rat) (k : Nat) :
    Array (Array Rat) × Array Rat :=
  let Lk := L[k]!
  let pk := A[k]![k]! - sumRange k (fun j =>
    let lkj := Lk[j]!
    if lkj == 0 then 0 else lkj * lkj * pivots[j]!)
  let L' : Array (Array Rat) := Array.ofFn (n := 15) fun i =>
    let Li := L[i.val]!
    if i.val == k then
      Li.set! k 1
    else if k < i.val then
      let s := sumRange k (fun j =>
        let lij := Li[j]!
        if lij == 0 then 0
        else
          let lkj := Lk[j]!
          if lkj == 0 then 0 else lij * lkj * pivots[j]!)
      Li.set! k ((A[i.val]![k]! - s) / pk)
    else
      Li.set! k 0
  (L', pivots.set! k pk)

def ldlRun (A : Array (Array Rat)) : Nat → Array (Array Rat) × Array Rat
  | 0 => (ldlInitL, Array.replicate 15 0)
  | k + 1 =>
      let prev := ldlRun A k
      if k < 15 then ldlStep A prev.1 prev.2 k else prev

def gramDomCheck (A L : Array (Array Rat)) (pivots : Array Rat) : Bool :=
  allRange 15 (fun k => ratLe 0 pivots[k]!) &&
  all2D 15 15 (fun i j =>
    let Li := L[i]!
    let Lj := L[j]!
    let s := sumRange 15 (fun k =>
      let lik := Li[k]!
      if lik == 0 then 0
      else
        let ljk := Lj[k]!
        if ljk == 0 then 0 else pivots[k]! * lik * ljk)
    A[i]![j]! == s)

def checkTree (Q : Array (Array Rat)) (R : Array (Array Rat)) : RawTree → Bool
  | .leaf ts =>
      let A := subMat15 Q (paidMatrix R ts)
      let lp := ldlRun A 15
      gramDomCheck A lp.1 lp.2
  | .split side left right =>
      side.size == 15 &&
      checkTree Q (R.push side) left &&
      checkTree Q (R.push (timesRow (-1) side)) right

def checkRawEntry (r : RawEntry) : Bool :=
  let w := entryWeights r.edges r.total r.price
  let (resp, coeffs) := proposeHarmonic r.stars r.edges r.total r.rods r.price
  checkHarmonic (25 + r.stars) r.edges r.rods w resp coeffs &&
  checkPhases r.phase coeffs &&
  checkTree (buildPhaseMatrix r.phase) initialRows r.tree

def checkPayloadNative (count limit : Nat) (encoded : String) : Bool :=
  match decodeRawEntries limit encoded with
  | some rs => rs.size == count && rs.all checkRawEntry
  | none => false

end DiskCovering.N25.Classification.NativeKernel
