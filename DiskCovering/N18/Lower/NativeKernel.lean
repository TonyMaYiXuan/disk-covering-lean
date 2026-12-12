module

@[expose] public section

/-!
Pure `Init`-only computational kernels for `N18`, compiled as native code
(`precompileModules = true`) to accelerate:
1. Compact base-36 + back-reference data decoding (`ForceData`, `TreeData`).
2. Integer difference-bound matrix closure (`IntegerDifferenceBounds`, `CensusAngles`).
3. Transported DBM comparison (`CensusDomain`).
-/

namespace DiskCovering.N18.Lower.NativeKernel

/-! ## Part 1: Compact Base-36 + Back-Reference Decoder -/

def digitByte (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 122 then some (b.toNat - 97 + 10)
  else none

def chunkBase : Nat := 131621703842267136 -- 36 ^ 11 < 2 ^ 57

def parseSmallNat (bytes : ByteArray) (pos stop acc : Nat) : Option Nat :=
  if pos < stop then
    match digitByte (bytes.get! pos) with
    | none => none
    | some d => parseSmallNat bytes (pos + 1) stop (acc * 36 + d)
  else some acc
termination_by stop - pos

def parseChunksRight (bytes : ByteArray) (start pos : Nat) (acc : Array Nat) :
    Option (Array Nat) :=
  if start < pos then
    let lo := if pos - start ≥ 11 then pos - 11 else start
    match parseSmallNat bytes lo pos 0 with
    | none => none
    | some v => parseChunksRight bytes start lo (acc.push v)
  else some acc
termination_by pos - start
decreasing_by split <;> omega

def pairUp (base : Nat) (chunks : Array Nat) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i + 1 < chunks.size then
    pairUp base chunks (i + 2) (out.push (chunks[i] + chunks[i + 1] * base))
  else if h' : i < chunks.size then
    out.push chunks[i]
  else out
termination_by chunks.size - i

def combineChunks : Nat → Nat → Array Nat → Nat
  | 0, _, chunks => chunks.getD 0 0
  | fuel + 1, base, chunks =>
      if chunks.size ≤ 1 then chunks.getD 0 0
      else combineChunks fuel (base * base) (pairUp base chunks 0 (Array.mkEmpty ((chunks.size + 1) / 2)))

def naturalSlice (bytes : ByteArray) (start stop : Nat) : Option Nat :=
  if stop ≤ start then none
  else if stop - start ≤ 11 then parseSmallNat bytes start stop 0
  else do
    let chunks ← parseChunksRight bytes start stop (Array.mkEmpty ((stop - start + 10) / 11))
    return combineChunks chunks.size chunkBase chunks

def integerSlice (bytes : ByteArray) (start stop : Nat) : Option Int :=
  if stop ≤ start then none
  else if bytes.get! start == 45 then
    (naturalSlice bytes (start + 1) stop).map (fun n => -(n : Int))
  else
    (naturalSlice bytes start stop).map Int.ofNat

def copyBack (distance : Nat) : Nat → Array Int → Option (Array Int)
  | 0, out => some out
  | count + 1, out => do
      let value ← out[out.size - distance]?
      copyBack distance count (out.push value)

def findByte (bytes : ByteArray) (target : UInt8) (pos stop : Nat) : Nat :=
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

def stepSlice (limit : Nat) (bytes : ByteArray) (start stop : Nat) (out : Array Int) :
    Option (Array Int) := do
  if stop ≤ start then none
  else if bytes.get! start == 64 then
    let comma := findByte bytes 44 (start + 1) stop
    if comma == stop then none
    else
      let distance ← naturalSlice bytes (start + 1) comma
      let count ← naturalSlice bytes (comma + 1) stop
      if distance = 0 || out.size < distance || count = 0 || limit - out.size < count
        then none else copyBack distance count out
  else
    if out.size < limit then return out.push (← integerSlice bytes start stop) else none

def scanTokens (limit : Nat) (bytes : ByteArray) (start : Nat) (_hstart : start < bytes.size)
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

def decodeCompact (limit : Nat) (encoded : String) : Option (Array Int) :=
  let bytes := encoded.toUTF8
  if h : 0 < bytes.size then
    scanTokens limit bytes 0 h (Array.mkEmpty (min limit 65536))
  else
    if limit = 0 then some #[] else none

/-! ## Part 2: Integer Difference-Bound Closure & Transported Domain Check -/

def dbmGet (t : Array (Array Int)) (i j : Nat) : Int :=
  (t.getD i #[]).getD j 0

def baseMatrixNative (B : Nat) : Array (Array Int) :=
  Array.ofFn (n := B) fun i =>
    Array.ofFn (n := B) fun j =>
      if i.val == j.val then 0
      else
        ((min (((j.val + B - i.val) % B) * 9372) 100000 : Nat) : Int) -
          (if j.val < i.val then 100000 else 0 : Int)

def stepTableNative (B : Nat) (t : Array (Array Int)) (src tgt : Nat) (w : Int) :
    Option (Array (Array Int)) :=
  if w + dbmGet t tgt src < 0 then none
  else if dbmGet t src tgt ≤ w then some t
  else
    let rowTgt := t.getD tgt #[]
    some (Array.ofFn (n := B) fun i =>
      let rowI := t.getD i.val #[]
      let mis := rowI.getD src 0 + w
      Array.ofFn (n := B) fun j =>
        min (rowI.getD j.val 0) (mis + rowTgt.getD j.val 0))

def closeTableNative (B : Nat) : List (Nat × Nat × Int) → Array (Array Int) → Option (Array (Array Int))
  | [], t => some t
  | (src, tgt, w) :: es, t =>
      match stepTableNative B t src tgt w with
      | none => none
      | some next => closeTableNative B es next

def checkDiagNonnegAux (B : Nat) (t : Array (Array Int)) : Nat → Bool
  | 0 => true
  | r + 1 =>
      let i := B - (r + 1)
      decide (0 ≤ dbmGet t i i) && checkDiagNonnegAux B t r

def angularCheckNative (B : Nat) (es : List (Nat × Nat × Int)) : Bool :=
  if 0 < B then
    match closeTableNative B es (baseMatrixNative B) with
    | none => false
    | some M => checkDiagNonnegAux B M B
  else false

def addCapWinNat (pos prev first : Nat) (wins : List (Int × Nat × Int)) (rem : Nat) :
    Nat × Nat × Nat × List (Int × Nat × Int) :=
  let step := rem + 1
  let w1 := if 0 < rem then wins ++ [(Int.ofNat pos, step, 19708)] else wins
  let w2 := if 0 < prev then w1 ++ [(Int.ofNat pos - Int.ofNat prev, prev + step, 33621)] else w1
  (pos + step, step, if first == 0 then step else first, w2)

def addFanWinNat (st : Nat × Nat × Nat × List (Int × Nat × Int)) (fan : List Nat) :
    Nat × Nat × Nat × List (Int × Nat × Int) :=
  let (pos, prev, first, wins) := st
  let fw := fan.foldl (fun acc r => acc + (r + 1)) 0
  fan.foldl (fun (p, pr, fi, ws) r => addCapWinNat p pr fi ws r)
    (pos, prev, first, wins ++ [(Int.ofNat pos, fw, 33621)])

def modelEdgesNat (B : Nat) (fans : List (List Nat)) : List (Nat × Nat × Int) :=
  let (_, prev, first, wins) := fans.foldl addFanWinNat (0, 0, 0, [])
  let allWins := wins ++ [(Int.ofNat B - Int.ofNat prev, prev + first, 33621)]
  allWins.map fun (fst, span, cap) =>
    let s := (Int.emod (fst - 1) (Int.ofNat B)).toNat
    let t := (Int.emod (fst + Int.ofNat span) (Int.ofNat B)).toNat
    let w := cap - (Int.ediv (fst + Int.ofNat span) (Int.ofNat B) -
      Int.ediv (fst - 1) (Int.ofNat B)) * 100000
    (s, t, w)

def angularCheckFansNative (B : Nat) (fans : List (List Nat)) : Bool :=
  if 0 < B then
    match closeTableNative B (modelEdgesNat B fans) (baseMatrixNative B) with
    | none => false
    | some M => checkDiagNonnegAux B M B
  else false

def closedModelTableNative (B : Nat) (es : List (Nat × Nat × Int)) : Array (Array Int) :=
  let base := baseMatrixNative B
  if 0 < B then
    (closeTableNative B es base).getD base
  else base

def anchorPreimageNat (B shift : Nat) (reflected : Bool) (j : Nat) : Nat :=
  (if reflected then shift + B - 1 - j else j + B - shift) % B

def phaseWrapNat (B shift : Nat) (reflected : Bool) (j : Nat) : Int :=
  let i := anchorPreimageNat B shift reflected j
  let z0 := anchorPreimageNat B shift reflected 0
  if reflected then (if z0 < i then 1 else 0)
  else (if i < z0 then 1 else 0)

def transportedBoundLeRat (B shift : Nat) (reflected : Bool)
    (M : Array (Array Int)) (i j : Nat) (target : Rat) : Bool :=
  let u := anchorPreimageNat B shift reflected i
  let v := anchorPreimageNat B shift reflected j
  let mval := if reflected then dbmGet M v u else dbmGet M u v
  let lhs := mval + 100000 * (phaseWrapNat B shift reflected j - phaseWrapNat B shift reflected i)
  decide (lhs * Int.ofNat target.den ≤ 100000 * target.num)

def transportedMatrixCheckJ (B shift : Nat) (reflected : Bool)
    (M : Array (Array Int)) (i : Nat) (rowT : Array Rat) : Nat → Bool
  | 0 => true
  | rj + 1 =>
      let j := B - (rj + 1)
      transportedBoundLeRat B shift reflected M i j (rowT.getD j 0) &&
        transportedMatrixCheckJ B shift reflected M i rowT rj

def transportedMatrixCheckI (B shift : Nat) (reflected : Bool)
    (M : Array (Array Int)) (target : Array (Array Rat)) : Nat → Bool
  | 0 => true
  | ri + 1 =>
      let i := B - (ri + 1)
      let rowT := target.getD i #[]
      transportedMatrixCheckJ B shift reflected M i rowT B &&
        transportedMatrixCheckI B shift reflected M target ri

def transportedMatrixCheckNative (B shift : Nat) (reflected : Bool)
    (M : Array (Array Int)) (target : Array (Array Rat)) : Bool :=
  transportedMatrixCheckI B shift reflected M target B

end DiskCovering.N18.Lower.NativeKernel
