module

@[expose] public section

namespace DiskCovering.Exact.Certificate.CompactStream

def b85Alphabet : String :=
  "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+,-./:;=?@[]^_~"

def b85DecTable : ByteArray := Id.run do
  let mut tbl := ByteArray.mk (Array.replicate 256 (255 : UInt8))
  let alpha := b85Alphabet.toUTF8
  for i in [0:alpha.size] do
    let b := alpha[i]!
    tbl := tbl.set! b.toNat i.toUInt8
  return tbl

/-- Decode our escape-free 85-character ASCII encoding into raw bytes.
    Each 5 characters represent 4 little-endian bytes via big-endian base-85 digits. -/
def decodeB85 (encoded : String) : Option ByteArray := Id.run do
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

def readUleb (bytes : ByteArray) (pos : Nat) : Option (Nat × Nat) := Id.run do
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
def unzigzag (signed : Bool) (u : Nat) : Int :=
  if !signed then Int.ofNat u
  else if u % 2 == 0 then Int.ofNat (u / 2)
  else -Int.ofNat (u / 2 + 1)

def revBits (x len : Nat) : Nat := Id.run do
  let mut r := 0
  let mut v := x
  for _ in [0:len] do
    r := (r <<< 1) ||| (v &&& 1)
    v := v >>> 1
  return r

def buildHuffLut (lens : Array Nat) : Option (Array UInt16) := Id.run do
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

structure BitReader where
  bytes : ByteArray
  bytePos : Nat
  bitBuf : UInt64
  bitCnt : Nat

@[inline]
def BitReader.refill (r : BitReader) : BitReader :=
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
def BitReader.readBits (r : BitReader) (w : Nat) : Option (Nat × BitReader) :=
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
def BitReader.readSym (r : BitReader) (lut : Array UInt16) : Option (Nat × BitReader) :=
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

def BitReader.readBigNat (r : BitReader) : Option (Nat × BitReader) := do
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
@[no_expose] def decode (limit : Nat) (encoded : String) : Option (Array Int) := Id.run do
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

structure Payload where
  size : Nat
  encoded : String
deriving Repr

def Payload.decode (p : Payload) : Option (Array Int) :=
  CompactStream.decode p.size p.encoded

structure Cursor where
  data : Array Int
  offset : Nat := 0

abbrev Reader (α : Type) := Cursor → Option (α × Cursor)

def readInt : Reader Int := fun c =>
  if h : c.offset < c.data.size then
    some (c.data[c.offset], { c with offset := c.offset + 1 })
  else
    none

def readNat : Reader Nat := fun c => do
  let (x, c') ← readInt c
  if x < 0 then none else some (x.toNat, c')

def readMany {α : Type} (read : Reader α) (count : Nat) : Reader (List α) :=
  let rec go (rem : Nat) (acc : List α) (c : Cursor) : Option (List α × Cursor) :=
    match rem with
    | 0 => some (acc.reverse, c)
    | k + 1 => do
      let (a, c') ← read c
      go k (a :: acc) c'
  go count []

def readList {α : Type} (read : Reader α) : Reader (List α) := fun c => do
  let (n, c') ← readNat c
  readMany read n c'

def readArray {α : Type} (read : Reader α) : Reader (Array α) := fun c => do
  let (n, c') ← readNat c
  let rec go (rem : Nat) (acc : Array α) (cur : Cursor) : Option (Array α × Cursor) :=
    match rem with
    | 0 => some (acc, cur)
    | k + 1 => do
      let (a, cur') ← read cur
      go k (acc.push a) cur'
  go n (Array.emptyWithCapacity n) c'

def parse {α : Type} (p : Payload) (read : Reader α) : Option α := do
  let data ← p.decode
  let (a, c) ← read ⟨data, 0⟩
  if c.offset == data.size then some a else none

end DiskCovering.Exact.Certificate.CompactStream
