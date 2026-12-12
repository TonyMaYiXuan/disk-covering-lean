module

public import Lean.Elab.Tactic.Decide

@[expose] public section

/-! Pure finite data decoding. Literals use signed base 36; `@d,n` copies n
integers from distance d in the preceding output, including overlap. Every
copy is checked and the exact output size is mandatory. No IO or external
decompressor participates in a certificate check. -/
namespace DiskCovering.Exact.Certificate.CompactData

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
      else combineChunks fuel (base * base) (pairUp base chunks 0 (Array.mkEmpty ((chunks.size + 1) / 2)))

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

private def copy (distance : Nat) : Nat → Array Int → Option (Array Int)
  | 0, out => some out
  | count + 1, out => do
      let value ← out[out.size - distance]?
      copy distance count (out.push value)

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
      if distance = 0 || out.size < distance || count = 0 || limit - out.size < count
        then none else copy distance count out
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
        if out'.size = limit then some out' else none
termination_by bytes.size - start
decreasing_by
  have hge := findByte_ge bytes 32 start bytes.size (Nat.le_of_lt _hstart)
  omega

@[no_expose] def decode (limit : Nat) (encoded : String) : Option (Array Int) :=
  let bytes := encoded.toUTF8
  if h : 0 < bytes.size then
    scanTokens limit bytes 0 h (Array.mkEmpty (min limit 65536))
  else
    if limit = 0 then some #[] else none

structure Payload where
  size : Nat
  encoded : String

def Payload.decode (p : Payload) : Option (Array Int) :=
  CompactData.decode p.size p.encoded

structure Cursor where
  data : Array Int
  offset : Nat := 0

abbrev Reader (α : Type) := Cursor → Option (α × Cursor)

def readInt : Reader Int := fun c => do
  return (← c.data[c.offset]?, { c with offset := c.offset + 1 })

def readNat : Reader Nat := fun c => do
  let (v, next) ← readInt c
  if v < 0 then none else some (v.toNat, next)

variable {α : Type}

/-- Read the remaining values into a reversed accumulator. -/
def readManyAux (read : Reader α) : Nat → Cursor → List α → Option (List α × Cursor)
  | 0, c, acc => some (acc.reverse, c)
  | n + 1, c, acc => do
      let (v, c) ← read c
      readManyAux read n c (v :: acc)

def readMany (read : Reader α) (n : Nat) : Reader (List α) :=
  fun c => readManyAux read n c []

def readList (read : Reader α) : Reader (List α) := fun c => do
  let (n, c) ← readNat c
  if c.data.size - c.offset < n then none else readMany read n c

def readArray (read : Reader α) : Reader (Array α) := fun c => do
  let (values, c) ← readList read c
  return (values.toArray, c)

def parse (p : Payload) (read : Reader α) : Option α := do
  let values ← p.decode
  let (v, c) ← read ⟨values, 0⟩
  if c.offset = values.size then some v else none

end DiskCovering.Exact.Certificate.CompactData
