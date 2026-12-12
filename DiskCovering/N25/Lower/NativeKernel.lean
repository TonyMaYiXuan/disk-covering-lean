module

@[expose] public section

/-!
Pure `Init`-only computational kernel for N25 exterior harmonic and phase
certificates. Compiled into its own precompiled `[[lean_lib]]` (`N25Native`)
with zero `DiskCovering` or `Mathlib` dependencies so `native_decide` executes
native machine code on macOS, Linux, and Windows.
-/

namespace DiskCovering.N25.Lower.NativeKernel

/-! ### Pure-`Init` CompactStream integer decoder -/

private def b85Alphabet : String :=
  "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+,-./:;=?@[]^_~"

private def b85DecTable : ByteArray := Id.run do
  let mut tbl := ByteArray.mk (Array.replicate 256 (255 : UInt8))
  let alpha := b85Alphabet.toUTF8
  for i in [0:alpha.size] do
    let b := alpha[i]!
    tbl := tbl.set! b.toNat i.toUInt8
  return tbl

/-- Decode our escape-free 85-character ASCII encoding into raw bytes.
    Each 5 characters represent 4 little-endian bytes via big-endian base-85 digits. -/
private def decodeB85 (encoded : String) : Option ByteArray := Id.run do
  let src := encoded.toUTF8
  let n := src.size
  let remChars := n % 5
  if remChars == 1 then
    return none
  let fullQuads := n / 5
  let remBytes := if remChars == 0 then 0 else remChars - 1
  let outLen := fullQuads * 4 + remBytes
  let mut out := ByteArray.emptyWithCapacity outLen
  let tbl := b85DecTable
  let mut i := 0
  while i + 5 <= n do
    let d0 := tbl[src[i]!.toNat]!
    let d1 := tbl[src[i + 1]!.toNat]!
    let d2 := tbl[src[i + 2]!.toNat]!
    let d3 := tbl[src[i + 3]!.toNat]!
    let d4 := tbl[src[i + 4]!.toNat]!
    if d0 >= 85 || d1 >= 85 || d2 >= 85 || d3 >= 85 || d4 >= 85 then
      return none
    let acc : UInt64 :=
      (((d0.toUInt64 * 85 + d1.toUInt64) * 85 + d2.toUInt64) * 85 + d3.toUInt64) * 85 + d4.toUInt64
    if acc >= 0x100000000 then
      return none
    out := out.push (acc &&& 0xFF).toUInt8
    out := out.push ((acc >>> 8) &&& 0xFF).toUInt8
    out := out.push ((acc >>> 16) &&& 0xFF).toUInt8
    out := out.push ((acc >>> 24) &&& 0xFF).toUInt8
    i := i + 5
  if remChars > 0 then
    let mut acc : UInt64 := 0
    for k in [0:remChars] do
      let d := tbl[src[i + k]!.toNat]!
      if d >= 85 then
        return none
      acc := acc * 85 + d.toUInt64
    let limit : UInt64 := (1 : UInt64) <<< (8 * remBytes).toUInt64
    if acc >= limit then
      return none
    for k in [0:remBytes] do
      out := out.push ((acc >>> (8 * k).toUInt64) &&& 0xFF).toUInt8
  return some out

private def readUleb (bytes : ByteArray) (pos : Nat) : Option (Nat × Nat) := Id.run do
  let mut p := pos
  let mut acc : Nat := 0
  let mut shift : Nat := 0
  while p < bytes.size do
    let b := bytes[p]!.toNat
    p := p + 1
    acc := acc + ((b &&& 0x7F) <<< shift)
    if (b &&& 0x80) == 0 then
      return some (acc, p)
    shift := shift + 7
    if shift > 65536 then
      return none
  return none

@[inline]
private def unzigzag (signed : Bool) (u : Nat) : Int :=
  if !signed then Int.ofNat u
  else if u % 2 == 0 then Int.ofNat (u / 2)
  else -Int.ofNat (u / 2 + 1)

private def revBits (x len : Nat) : Nat := Id.run do
  let mut r := 0
  let mut v := x
  for _ in [0:len] do
    r := (r <<< 1) ||| (v &&& 1)
    v := v >>> 1
  return r

private def buildHuffLut (lens : Array Nat) : Option (Array UInt16) := Id.run do
  if lens.size != 16 then
    return none
  let mut blCount := Array.replicate 9 0
  for sym in [0:16] do
    let l := lens[sym]!
    if l > 8 then
      return none
    if l > 0 then
      blCount := blCount.set! l (blCount[l]! + 1)
  let mut nextCode := Array.replicate 9 0
  let mut code := 0
  for bits in [1:9] do
    code := (code + blCount[bits - 1]!) <<< 1
    if code + blCount[bits]! > (1 <<< bits) then
      return none
    nextCode := nextCode.set! bits code
  let mut lut := Array.replicate 256 (0 : UInt16)
  for sym in [0:16] do
    let l := lens[sym]!
    if l > 0 then
      let c := nextCode[l]!
      nextCode := nextCode.set! l (c + 1)
      let rc := revBits c l
      let entry : UInt16 := ((sym <<< 4) ||| l).toUInt16
      let step := 1 <<< l
      let mut idx := rc
      while idx < 256 do
        lut := lut.set! idx entry
        idx := idx + step
  return some lut

private structure BitReader where
  bytes : ByteArray
  bytePos : Nat
  bitBuf : UInt64
  bitCnt : Nat

@[inline]
private def BitReader.refill (r : BitReader) : BitReader :=
  if r.bitCnt >= 48 || r.bytePos >= r.bytes.size then r
  else
    let rec go (pos cnt : Nat) (buf : UInt64) : Nat × Nat × UInt64 :=
      if cnt <= 56 then
        if h : pos < r.bytes.size then
          let b := r.bytes[pos].toUInt64
          go (pos + 1) (cnt + 8) (buf ||| (b <<< cnt.toUInt64))
        else (pos, cnt, buf)
      else (pos, cnt, buf)
    termination_by r.bytes.size - pos
    let (pos', cnt', buf') := go r.bytePos r.bitCnt r.bitBuf
    { r with bytePos := pos', bitBuf := buf', bitCnt := cnt' }

@[inline]
private def BitReader.readBits (r : BitReader) (w : Nat) : Option (Nat × BitReader) :=
  if w == 0 then some (0, r)
  else if w > 48 then none
  else
    let r' := r.refill
    if r'.bitCnt < w then none
    else
      let mask : UInt64 := ((1 : UInt64) <<< w.toUInt64) - 1
      let val := (r'.bitBuf &&& mask).toNat
      some (val, { r' with bitBuf := r'.bitBuf >>> w.toUInt64, bitCnt := r'.bitCnt - w })

@[inline]
private def BitReader.readSym (r : BitReader) (lut : Array UInt16) : Option (Nat × BitReader) :=
  let r' := r.refill
  if r'.bitCnt == 0 then none
  else
    let idx := (r'.bitBuf &&& 255).toNat
    let entry := lut[idx]!
    let len := (entry &&& 15).toNat
    if len == 0 || r'.bitCnt < len then none
    else
      let sym := (entry >>> 4).toNat
      some (sym, { r' with bitBuf := r'.bitBuf >>> len.toUInt64, bitCnt := r'.bitCnt - len })

private def BitReader.readBigNat (r : BitReader) : Option (Nat × BitReader) := do
  let (nb0, r1) ← r.readBits 8
  let (nb, br0) ←
    if nb0 == 255 then r1.readBits 16
    else pure (nb0, r1)
  let rec go4 (rem : Nat) (acc : Nat) (br : BitReader) : Option (Nat × BitReader) :=
    if rem >= 4 then
      let br' := br.refill
      if br'.bitCnt < 32 then none
      else
        let b0 := (br'.bitBuf &&& 0xFF).toNat
        let b1 := ((br'.bitBuf >>> 8) &&& 0xFF).toNat
        let b2 := ((br'.bitBuf >>> 16) &&& 0xFF).toNat
        let b3 := ((br'.bitBuf >>> 24) &&& 0xFF).toNat
        let w32 := (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
        go4 (rem - 4) ((acc <<< 32) + w32)
          { br' with bitBuf := br'.bitBuf >>> 32, bitCnt := br'.bitCnt - 32 }
    else if rem > 0 then do
      let (b, br') ← br.readBits 8
      go4 (rem - 1) ((acc <<< 8) + b) br'
    else
      some (acc, br)
  termination_by rem
  go4 nb 0 br0

/-- Decode a CompactStream Base85 string into an exact integer array of length `limit`. -/
private def csDecode (limit : Nat) (encoded : String) : Option (Array Int) := Id.run do
  let some bytes := decodeB85 encoded | return none
  if bytes.size < 21 then return none
  if bytes[0]! != 0x43 || bytes[1]! != 0x53 || bytes[2]! != 1 then
    return none
  let flags := bytes[3]!.toNat
  let signed := (flags &&& 1) != 0
  let hasStride := (flags &&& 2) != 0
  let hasMul := (flags &&& 4) != 0
  let hasDict := (flags &&& 8) != 0
  let mut pos := 4
  let some (count, pos1) := readUleb bytes pos | return none
  pos := pos1
  if count != limit then
    return none
  let mut stride : Nat := 0
  if hasStride then
    let some (st, p) := readUleb bytes pos | return none
    if st == 0 then return none
    stride := st
    pos := p
  let mut scaleMul : Int := 1
  if hasMul then
    let some (m, p) := readUleb bytes pos | return none
    if m == 0 then return none
    scaleMul := Int.ofNat m
    pos := p
  let mut dict : Array Int := #[]
  if hasDict then
    if pos >= bytes.size then return none
    let dlen := bytes[pos]!.toNat
    pos := pos + 1
    if dlen == 0 || dlen > 64 then return none
    dict := Array.emptyWithCapacity dlen
    for _ in [0:dlen] do
      let some (u, p) := readUleb bytes pos | return none
      dict := dict.push (unzigzag signed u)
      pos := p
  if pos + 16 > bytes.size then
    return none
  let mut widths : Array Nat := Array.emptyWithCapacity 8
  for k in [0:8] do
    let w := bytes[pos + k]!.toNat
    if w > 40 then return none
    widths := widths.push w
  pos := pos + 8
  let mut huffLens : Array Nat := Array.emptyWithCapacity 16
  for k in [0:8] do
    let b := bytes[pos + k]!.toNat
    huffLens := huffLens.push (b &&& 15)
    huffLens := huffLens.push (b >>> 4)
  pos := pos + 8
  let some lut := buildHuffLut huffLens | return none
  let mut br : BitReader := { bytes := bytes, bytePos := pos, bitBuf := 0, bitCnt := 0 }
  let mut out : Array Int := Array.emptyWithCapacity count
  while out.size < count do
    let some (sym, br1) := br.readSym lut | return none
    br := br1
    if sym < 8 then
      let w := widths[sym]!
      let some (u, br2) := br.readBits w | return none
      br := br2
      out := out.push (unzigzag signed u)
    else if sym == 8 then
      let some (bw, br2) := br.readBits 6 | return none
      if bw > 40 then return none
      let some (u, br3) := br2.readBits bw | return none
      br := br3
      out := out.push (scaleMul * unzigzag signed u)
    else if sym == 9 then
      let some (idx, br2) := br.readBits 6 | return none
      if h : idx < dict.size then
        br := br2
        out := out.push dict[idx]
      else
        return none
    else if sym == 10 then
      let some (dm1, br2) := br.readBits 12 | return none
      let some (lm2, br3) := br2.readBits 4 | return none
      br := br3
      let dist := dm1 + 1
      let len := lm2 + 2
      if dist > out.size || out.size + len > count then return none
      for _ in [0:len] do
        out := out.push out[out.size - dist]!
    else if sym == 11 then
      let some (largeFlag, br2) := br.readBits 1 | return none
      let mut dist := 0
      let mut len := 0
      let mut br3 := br2
      if largeFlag == 0 then
        let some (dm1, b2) := br2.readBits 14 | return none
        let some (lm2, b3) := b2.readBits 6 | return none
        dist := dm1 + 1
        len := lm2 + 2
        br3 := b3
      else
        let some (dm1, b2) := br2.readBits 22 | return none
        let some (lm2, b3) := b2.readBits 14 | return none
        dist := dm1 + 1
        len := lm2 + 2
        br3 := b3
      br := br3
      if dist > out.size || out.size + len > count then return none
      for _ in [0:len] do
        out := out.push out[out.size - dist]!
    else if sym == 12 then
      let some (dm1, br2) := br.readBits 12 | return none
      let some (lm2, br3) := br2.readBits 4 | return none
      br := br3
      let dist := dm1 + 1
      let len := lm2 + 2
      if dist > out.size || out.size + len > count then return none
      let base := out.size - dist
      if base + 1 < len then return none
      for k in [0:len] do
        out := out.push out[base - k]!
    else if sym == 13 then
      if out.size == 0 then return none
      let some (largeFlag, br2) := br.readBits 1 | return none
      let mut repCnt := 0
      let mut br3 := br2
      if largeFlag == 0 then
        let some (c, b2) := br2.readBits 5 | return none
        repCnt := c + 1
        br3 := b2
      else
        let some (c, b2) := br2.readBits 18 | return none
        repCnt := c + 1
        br3 := b2
      br := br3
      if out.size + repCnt > count then return none
      let val := out[out.size - 1]!
      for _ in [0:repCnt] do
        out := out.push val
    else if sym == 14 then
      let some (u, br2) := br.readBigNat | return none
      br := br2
      out := out.push (unzigzag signed u)
    else if sym == 15 then
      let some (dm1, br2) := br.readBits 6 | return none
      br := br2
      let dist := dm1 + 1
      if dist > out.size then return none
      out := out.push out[out.size - dist]!
    else
      return none
  if out.size != count then
    return none
  if stride > 0 then
    for i in [stride:count] do
      let prev := out[i - stride]!
      let cur := out[i]!
      out := out.set! i (prev + cur)
  return some out

@[no_expose] def decodeCompact (limit : Nat) (encoded : String) : Option (Array Int) :=
  csDecode limit encoded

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

end DiskCovering.N25.Lower.NativeKernel
