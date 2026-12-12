module

@[expose] public section

/-!
Pure `Init`-only computational kernels for N28 (`Area.CompactLedger`,
`Area.Network`, `Area.SupportedSchur`, and `Classification.PatchDense`).
Placed in its own precompiled `[[lean_lib]]` (`N28Native`) with zero
`DiskCovering` or `Mathlib` dependencies so Lake compiles only this module
to a native shared library across macOS, Linux, and Windows.
-/

namespace DiskCovering.N28.Lower.NativeKernel

/-! ### 1. Pure-`Init` `CompactData` decoder and `CompactLedger` assembler -/

@[inline] private def digitByte (b : UInt8) : Option Nat :=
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
      if distance = 0 || out.size < distance || count = 0 || limit - out.size < count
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
        if out'.size = limit then some out' else none
termination_by bytes.size - start
decreasing_by
  have hge := findByte_ge bytes 32 start bytes.size (Nat.le_of_lt _hstart)
  omega

@[no_expose, noinline] def decodeCompact (limit : Nat) (encoded : String) : Option (Array Int) :=
  let bytes := encoded.toUTF8
  if h : 0 < bytes.size then
    scanTokens limit bytes 0 h (Array.mkEmpty (min limit 65536))
  else
    if limit = 0 then some #[] else none

@[no_expose, noinline] def compactKeys (count : Nat) (stream : String) : List Nat := Id.run do
  let some values := decodeCompact count stream | return []
  let mut prev : Int := 0
  let mut ids : Array Nat := Array.mkEmpty values.size
  for v in values do
    prev := prev + v
    if prev < 0 then return []
    ids := ids.push prev.toNat
  return ids.toList

private def digits36 (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | k + 1 =>
    let r := n % 36
    let d := Char.ofNat (if r < 10 then 48 + r else 87 + r)
    let rest := d :: acc
    if n < 36 then rest else digits36 k (n / 36) rest

@[no_expose] def literal36 (v : Int) : String :=
  let n := v.natAbs
  let s := String.ofList (digits36 (n + 1) n [])
  if v < 0 then "-" ++ s else s

private def smallLiterals36 : Array String :=
  ((List.range 255).map fun (i : Nat) => literal36 ((i : Int) - 127)).toArray

@[no_expose, noinline] def compactAssemble (slots values palette : Array Int) (factor : Nat) :
    Option (Nat × String) := do
  let mut k := 0
  let mut out := ""
  let mut first := true
  for x in slots do
    let tok ←
      if x == -128 || x == -129 then
        let v ← values[k]?
        k := k + 1
        pure (literal36 (if x == -129 then v * (factor : Int) else v))
      else if 128 ≤ x then
        let v ← palette[(x - 128).toNat]?
        pure (literal36 v)
      else
        if x < -127 then none
        else smallLiterals36[(x + 127).toNat]?
    if first then
      out := tok
      first := false
    else
      out := (out.push ' ') ++ tok
  if k != values.size then none
  else some (slots.size, out)

@[no_expose, noinline] def compactPayload (shapeSize : Nat) (shapeText : String)
    (amtSize : Nat) (amtText : String) : Nat × String :=
  (do
    let slots ← decodeCompact shapeSize shapeText
    let values ← decodeCompact amtSize amtText
    compactAssemble slots values #[] 1).getD (1, "")

@[no_expose, noinline] def compactPriced (factor : Nat)
    (palSize : Nat) (palText : String)
    (shapeSize : Nat) (shapeText : String)
    (amtSize : Nat) (amtText : String) : Nat × String :=
  (do
    let vs ← decodeCompact palSize palText
    let slots ← decodeCompact shapeSize shapeText
    let values ← decodeCompact amtSize amtText
    compactAssemble slots values vs factor).getD (1, "")

@[no_expose, noinline] def compactPacked24 (factor total : Nat)
    (palSize : Nat) (palText : String)
    (shapeSize : Nat) (shapeText : String)
    (packSize : Nat) (packText : String)
    (extraSize : Nat) (extraText : String) : Nat × String :=
  (do
    let vs ← decodeCompact palSize palText
    let slots ← decodeCompact shapeSize shapeText
    let groups ← decodeCompact packSize packText
    let exceptions ← decodeCompact extraSize extraText
    if groups.size != (total + 14) / 15 then none
    else
      let mut prices : Array Int := Array.mkEmpty total
      let mut cursor := 0
      for g in groups do
        if g < 0 then return ← none
        let mut v := g.toNat
        for _ in [:min 15 (total - prices.size)] do
          let digit := v % 16777216
          v := v / 16777216
          if digit == 16777215 then
            let x ← exceptions[cursor]?
            prices := prices.push x
            cursor := cursor + 1
          else
            prices := prices.push (digit : Int)
        if v != 0 then return ← none
      if total != prices.size || cursor != exceptions.size then none
      else compactAssemble slots prices vs factor).getD (1, "")

/-! ### 2. Pure-`Init` raw price-row decoder for `Area.Network` -/

structure RawArc where
  i : Fin 86
  j : Fin 86
  sign : Int
  deriving DecidableEq

structure RawAdj where
  i : Fin 86
  j : Fin 86
  wNum : Int
  wDen : Nat
  aNum : Int
  aDen : Nat
  part : Nat
  coef : Int

structure RawWeighted where
  i : Fin 86
  j : Fin 86
  wNum : Int
  wDen : Nat
  coef : Int

inductive RawCharge where
  | rod (i j : Fin 86) (price : Nat) (cNum : Int) (cDen : Nat)
  | equalPair (h i j : Fin 86) (x y : Int) (factor : Nat)
  | face (a b c : Fin 86) (x y z : Int) (factor : Nat)
  | winding (arcs : List RawArc) (fifth : Nat)
  | lowerNorm (i : Fin 86) (price : Nat) (fNum : Int) (fDen : Nat)
  | upperNorm (i : Fin 86) (price : Nat) (cNum : Int) (cDen : Nat)
  | diagonal (i : Fin 86) (price : Int)
  | upperArea (arcs : List RawArc) (price : Nat) (cNum : Int) (cDen : Nat)
  | mixedArea (arcs : List RawArc) (price : Nat) (cNum : Int) (cDen : Nat) (extras : List RawAdj)
  | weightedArea (arcs : List RawArc) (price : Nat) (cNum : Int) (cDen : Nat) (edges : List RawWeighted)
  | lowerArea (arcs : List RawArc) (price : Nat) (bNum : Int) (bDen : Nat)

structure RawPriceRow where
  key : Nat
  charges : List RawCharge

abbrev RawParser (α : Type) := Array Int → Nat → Option (α × Nat)

@[inline] def rInt : RawParser Int := fun a off =>
  if h : off < a.size then some (a[off], off + 1) else none

@[inline] def rNat : RawParser Nat := fun a off =>
  if h : off < a.size then
    let v := a[off]
    if v < 0 then none else some (v.toNat, off + 1)
  else none

@[inline] private def rSite : RawParser (Fin 86) := fun a off =>
  if h : off < a.size then
    let v := a[off]
    if v < 0 then none
    else
      let n := v.toNat
      if hn : n < 86 then some (⟨n, hn⟩, off + 1) else none
  else none

@[inline] private def rRat : RawParser (Int × Nat) := fun a off => do
  let (n, off) ← rInt a off
  let (d, off) ← rNat a off
  if d == 0 then none else some ((n, d), off)

def rManyAux {α : Type} (p : RawParser α) (a : Array Int) :
    Nat → Nat → List α → Option (List α × Nat)
  | 0, off, acc => some (acc.reverse, off)
  | n + 1, off, acc => do
      let (v, off) ← p a off
      rManyAux p a n off (v :: acc)

@[inline] def rList {α : Type} (p : RawParser α) : RawParser (List α) := fun a off => do
  let (n, off) ← rNat a off
  if a.size - off < n then none else rManyAux p a n off []

private def rArc : RawParser RawArc := fun a off => do
  let (i, off) ← rSite a off
  let (j, off) ← rSite a off
  let (s, off) ← rInt a off
  return (⟨i, j, s⟩, off)

private def rAdj : RawParser RawAdj := fun a off => do
  let (i, off) ← rSite a off
  let (j, off) ← rSite a off
  let ((wn, wd), off) ← rRat a off
  let ((an, ad), off) ← rRat a off
  let (part, off) ← rNat a off
  let (coef, off) ← rInt a off
  return (⟨i, j, wn, wd, an, ad, part, coef⟩, off)

private def rWeighted : RawParser RawWeighted := fun a off => do
  let (i, off) ← rSite a off
  let (j, off) ← rSite a off
  let ((wn, wd), off) ← rRat a off
  let (coef, off) ← rInt a off
  return (⟨i, j, wn, wd, coef⟩, off)

private def rCharge : RawParser RawCharge := fun a off => do
  let (tag, off) ← rNat a off
  match tag with
  | 0 =>
    let (i, off) ← rSite a off
    let (j, off) ← rSite a off
    let (w, off) ← rNat a off
    let ((cn, cd), off) ← rRat a off
    return (.rod i j w cn cd, off)
  | 1 =>
    let (i, off) ← rSite a off
    let (w, off) ← rInt a off
    return (.diagonal i w, off)
  | 2 =>
    let (arcs, off) ← rList rArc a off
    let (w, off) ← rNat a off
    let ((cn, cd), off) ← rRat a off
    return (.upperArea arcs w cn cd, off)
  | 3 =>
    let (arcs, off) ← rList rArc a off
    let (w, off) ← rNat a off
    let ((bn, bd), off) ← rRat a off
    return (.lowerArea arcs w bn bd, off)
  | 4 =>
    let (h, off) ← rSite a off
    let (i, off) ← rSite a off
    let (j, off) ← rSite a off
    let (x, off) ← rInt a off
    let (y, off) ← rInt a off
    let (f, off) ← rNat a off
    return (.equalPair h i j x y f, off)
  | 5 =>
    let (u, off) ← rSite a off
    let (v, off) ← rSite a off
    let (w, off) ← rSite a off
    let (x, off) ← rInt a off
    let (y, off) ← rInt a off
    let (z, off) ← rInt a off
    let (f, off) ← rNat a off
    return (.face u v w x y z f, off)
  | 6 =>
    let (arcs, off) ← rList rArc a off
    let (w, off) ← rNat a off
    return (.winding arcs w, off)
  | 7 =>
    let (i, off) ← rSite a off
    let (w, off) ← rNat a off
    let ((cn, cd), off) ← rRat a off
    return (.upperNorm i w cn cd, off)
  | 8 =>
    let (arcs, off) ← rList rArc a off
    let (w, off) ← rNat a off
    let ((cn, cd), off) ← rRat a off
    let (ex, off) ← rList rAdj a off
    return (.mixedArea arcs w cn cd ex, off)
  | 9 =>
    let (arcs, off) ← rList rArc a off
    let (w, off) ← rNat a off
    let ((cn, cd), off) ← rRat a off
    let (es, off) ← rList rWeighted a off
    return (.weightedArea arcs w cn cd es, off)
  | 10 =>
    let (i, off) ← rSite a off
    let (w, off) ← rNat a off
    let ((fn, fd), off) ← rRat a off
    return (.lowerNorm i w fn fd, off)
  | _ => none

private def rPriceRow : RawParser RawPriceRow := fun a off => do
  let (k, off) ← rNat a off
  let (cs, off) ← rList rCharge a off
  return (⟨k, cs⟩, off)

/-- Fast native parser for `-1`-prefixed price-row payloads. Returns `none`
when malformed or not `-1`-prefixed (so callers can fall back to `.gram`). -/
@[no_expose, noinline] def decodeRawPriceRows (values : Array Int) : Option (List RawPriceRow) := do
  let (tag, off) ← rInt values 0
  if tag != -1 then none
  else
    let (rows, off') ← rList rPriceRow values off
    if off' == values.size then some rows else none

/-! ### 3. Pure-`Init` `HermitianSchur` integer elimination kernel -/

abbrev HTable := Array (Array Int)

@[inline] def hZero (n : Nat) : HTable :=
  Array.replicate n (Array.replicate n 0)

@[inline] def hAdd (t : HTable) (a b : Nat) (v : Int) : HTable :=
  if ha : a < t.size then
    let row := t[a]
    if hb : b < row.size then
      t.set a (row.set b (row[b] + v))
    else t
  else t

@[inline] def hGet (t : HTable) (i j : Nat) : Int :=
  (t.getD i #[]).getD j 0

/-- Build the integer Hermitian tables `(A, B)` from raw `(tag, a, b, num, den)` atoms:
`tag = 0` norm, `tag = 1` rod, `tag = 2` cross. -/
@[noinline] def buildSchurTables (n M : Nat)
    (items : List (UInt8 × Nat × Nat × Int × Nat)) : HTable × HTable :=
  items.foldl (fun st item =>
    let (tag, a, b, num, den) := item
    let h : Int := num * Int.ofNat (M / den)
    if tag == 0 then
      (hAdd st.1 a a (2 * h), st.2)
    else if tag == 1 then
      let A1 := hAdd st.1 a a (2 * h)
      let A2 := hAdd A1 b b (2 * h)
      let A3 := hAdd A2 a b (-(2 * h))
      let A4 := hAdd A3 b a (-(2 * h))
      (A4, st.2)
    else
      let B1 := hAdd st.2 a b h
      let B2 := hAdd B1 b a (-h)
      (st.1, B2)) (hZero n, hZero n)

def allZeroTail (ak bk : Array Int) (j n : Nat) : Bool :=
  if j < n then
    if ak.getD j 0 == 0 && bk.getD j 0 == 0 then
      allZeroTail ak bk (j + 1) n
    else false
  else true
termination_by n - j

def countActiveTail (ak bk : Array Int) (j n acc : Nat) : Nat :=
  if j < n then
    let acc' := if ak.getD j 0 != 0 || bk.getD j 0 != 0 then acc + 1 else acc
    countActiveTail ak bk (j + 1) n acc'
  else acc
termination_by n - j

def elimRowA (n : Nat) (A : HTable) (ak bk : Array Int) (k : Nat) (p : Int)
    (cnt : Nat) (i : Nat) : Array Int :=
  if i ≤ k then Array.replicate n 0
  else
    let rowA := A.getD i #[]
    let aki := ak.getD i 0
    let bki := bk.getD i 0
    if aki == 0 && bki == 0 then
      Array.ofFn (n := n) fun j => if j.val ≤ k then 0 else rowA.getD j.val 0
    else
      let diagVal := rowA.getD i 0 - (aki * aki + bki * bki + p - 1) / p - 2 * Int.ofNat (cnt - 1)
      Array.ofFn (n := n) fun j =>
        if j.val ≤ k then 0
        else if j.val == i then diagVal
        else
          let akj := ak.getD j.val 0
          let bkj := bk.getD j.val 0
          if akj != 0 || bkj != 0 then
            if i < j.val then rowA.getD j.val 0 - (aki * akj + bki * bkj) / p
            else (A.getD j.val #[]).getD i 0 - (akj * aki + bkj * bki) / p
          else rowA.getD j.val 0

def elimRowB (n : Nat) (B : HTable) (ak bk : Array Int) (k : Nat) (p : Int)
    (i : Nat) : Array Int :=
  if i ≤ k then Array.replicate n 0
  else
    let rowB := B.getD i #[]
    let aki := ak.getD i 0
    let bki := bk.getD i 0
    if aki == 0 && bki == 0 then
      Array.ofFn (n := n) fun j =>
        if j.val ≤ k || j.val == i then 0 else rowB.getD j.val 0
    else
      Array.ofFn (n := n) fun j =>
        if j.val ≤ k || j.val == i then 0
        else
          let akj := ak.getD j.val 0
          let bkj := bk.getD j.val 0
          if akj != 0 || bkj != 0 then
            if i < j.val then rowB.getD j.val 0 - (aki * bkj - bki * akj) / p
            else -((B.getD j.val #[]).getD i 0 - (akj * bki - bkj * aki) / p)
          else rowB.getD j.val 0

@[noinline] def runSchur (n k : Nat) (st : HTable × HTable) : Bool :=
  if k < n then
    let ak := st.1.getD k #[]
    let bk := st.2.getD k #[]
    let p := ak.getD k 0
    if p == 0 then
      if allZeroTail ak bk (k + 1) n then
        runSchur n (k + 1) st
      else false
    else if 0 < p then
      let cnt := countActiveTail ak bk (k + 1) n 0
      let nextA := Array.ofFn (n := n) fun i => elimRowA n st.1 ak bk k p cnt i.val
      let nextB := Array.ofFn (n := n) fun i => elimRowB n st.2 ak bk k p i.val
      runSchur n (k + 1) (nextA, nextB)
    else false
  else true
termination_by n - k

def collectActive (ak bk : Array Int) (j n : Nat) (acc : Array Nat) : Array Nat :=
  if j < n then
    let acc' := if ak.getD j 0 != 0 || bk.getD j 0 != 0 then acc.push j else acc
    collectActive ak bk (j + 1) n acc'
  else acc
termination_by n - j

def updateRowA (rowA : Array Int) (ak bk : Array Int) (aki bki p : Int)
    (active : Array Nat) (idx : Nat) : Array Int :=
  if h : idx < active.size then
    let j := active[idx]
    let akj := ak.getD j 0
    let bkj := bk.getD j 0
    let t1 := if aki == 0 || akj == 0 then 0 else aki * akj
    let t2 := if bki == 0 || bkj == 0 then 0 else bki * bkj
    let num := if t1 == 0 then t2 else if t2 == 0 then t1 else t1 + t2
    let rowA' :=
      if num == 0 then rowA
      else if hj : j < rowA.size then
        rowA.set j (rowA[j] - num / p)
      else rowA
    updateRowA rowA' ak bk aki bki p active (idx + 1)
  else rowA
termination_by active.size - idx

def updateRowB (rowB : Array Int) (ak bk : Array Int) (aki bki p : Int)
    (active : Array Nat) (idx : Nat) : Array Int :=
  if h : idx < active.size then
    let j := active[idx]
    let akj := ak.getD j 0
    let bkj := bk.getD j 0
    let t1 := if aki == 0 || bkj == 0 then 0 else aki * bkj
    let t2 := if bki == 0 || akj == 0 then 0 else bki * akj
    let num := if t2 == 0 then t1 else if t1 == 0 then -t2 else t1 - t2
    let rowB' :=
      if num == 0 then rowB
      else if hj : j < rowB.size then
        rowB.set j (rowB[j] - num / p)
      else rowB
    updateRowB rowB' ak bk aki bki p active (idx + 1)
  else rowB
termination_by active.size - idx

def updateActiveRows (A B : HTable) (ak bk : Array Int) (p : Int)
    (active : Array Nat) (idx : Nat) : HTable × HTable :=
  if h : idx < active.size then
    let i := active[idx]
    let aki := ak.getD i 0
    let bki := bk.getD i 0
    let diagSub := (aki * aki + bki * bki + p - 1) / p + 2 * Int.ofNat (active.size - 1)
    let A' :=
      if hi : i < A.size then
        let rowA := A[i]
        let A0 := A.set i #[]
        let rowA1 := if hi2 : i < rowA.size then rowA.set i (rowA[i] - diagSub) else rowA
        let rowA2 := updateRowA rowA1 ak bk aki bki p active (idx + 1)
        A0.set i rowA2 (by simp [A0, hi])
      else A
    let B' :=
      if hi : i < B.size then
        let rowB := B[i]
        let B0 := B.set i #[]
        let rowB1 := updateRowB rowB ak bk aki bki p active (idx + 1)
        B0.set i rowB1 (by simp [B0, hi])
      else B
    updateActiveRows A' B' ak bk p active (idx + 1)
  else (A, B)
termination_by active.size - idx

@[noinline] def runSchurFast (n k : Nat) (st : HTable × HTable) : Bool :=
  if k < n then
    let ak := st.1.getD k #[]
    let bk := st.2.getD k #[]
    let p := ak.getD k 0
    if p == 0 then
      if allZeroTail ak bk (k + 1) n then
        runSchurFast n (k + 1) st
      else false
    else if 0 < p then
      let active := collectActive ak bk (k + 1) n #[]
      if active.isEmpty then
        runSchurFast n (k + 1) st
      else
        let st' := updateActiveRows st.1 st.2 ak bk p active 0
        runSchurFast n (k + 1) st'
    else false
  else true
termination_by n - k

/-! ### 4. Pure-`Init` `PatchDense` bitset DFS kernel -/

@[inline] def clearBits (x cut : Nat) : Nat := x ^^^ (x &&& cut)

def popCap : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => if m == 0 then 0 else 1 + popCap n (m &&& (m - 1))

@[inline] def dropHigh (x : Nat) : Nat := x ^^^ (2 ^ x.log2)

def popHigh : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x == 0 then 0 else 1 + popHigh n (dropHigh x)

def allBits (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, mask => if mask == 0 then true else f mask.log2 && allBits f n (dropHigh mask)

def chooseEdge (opts : Array Nat) (free : Nat) :
    Nat → Nat → Option Nat → Nat → Option Nat
  | 0, _, best, _ => best
  | n + 1, wait, best, cost =>
    if wait == 0 || cost == 0 then best else
      let i := wait.log2
      let score := popCap cost (free &&& opts.getD i 0)
      if score < cost then chooseEdge opts free n (dropHigh wait) (some i) score
      else chooseEdge opts free n (dropHigh wait) best cost

@[inline] def branchMask (opts : Array Nat) (ne nf wait free : Nat) : Nat :=
  match chooseEdge opts free ne wait none (nf + 1) with
  | none => free
  | some i => free &&& opts.getD i 0

def closeEdges (opts : Array Nat) (wait : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => (if wait.testBit e then opts.getD e 0 else 0) ||| closeEdges opts wait es

@[noinline] def denseLoop (opts stepEdgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (ne nf : Nat) (onLeaf : List Nat → Bool) : Nat → Nat → Nat → List Nat → Bool
  | 0, wait, _, chosen => wait != 0 || onLeaf chosen
  | n + 1, wait, free, chosen =>
    if popHigh (3 * (n + 1) + 1) wait > 3 * (n + 1) then true
    else
      allBits (fun i =>
        let em := stepEdgeMasks.getD i 0
        let close := closeEdges opts wait (stepEdges.getD i [])
        denseLoop opts stepEdgeMasks stepEdges ne nf onLeaf n
          (wait ^^^ em) (clearBits free (2 ^ i ||| close)) (i :: chosen))
        nf (branchMask opts ne nf wait free)

@[noinline] def denseSliceLoop (opts stepEdgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (ne nf : Nat) (onLeaf : List Nat → Bool) (parts key : Nat) :
    Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, n, wait, free, path, chosen =>
    if path % parts == key then
      denseLoop opts stepEdgeMasks stepEdges ne nf onLeaf n wait free chosen
    else true
  | _ + 1, 0, wait, free, path, chosen =>
    if path % parts == key then
      denseLoop opts stepEdgeMasks stepEdges ne nf onLeaf 0 wait free chosen
    else true
  | depth + 1, n + 1, wait, free, path, chosen =>
    if popHigh (3 * (n + 1) + 1) wait > 3 * (n + 1) then true
    else
      allBits (fun i =>
        let em := stepEdgeMasks.getD i 0
        let close := closeEdges opts wait (stepEdges.getD i [])
        denseSliceLoop opts stepEdgeMasks stepEdges ne nf onLeaf parts key depth n
          (wait ^^^ em) (clearBits free (2 ^ i ||| close)) (31 * path + i) (i :: chosen))
        nf (branchMask opts ne nf wait free)

/-! ### 5. Pure-`Init` `Energy.Network` price-row verifier -/

structure Q where
  num : Int
  den : Nat
  deriving BEq, DecidableEq, Inhabited

namespace Q

def zero : Q := ⟨0, 1⟩

def mkNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else if n == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    if g ≤ 1 then ⟨n, d⟩
    else ⟨n.tdiv (g : Int), d / g⟩

def add (a b : Q) : Q :=
  if a.den == b.den then mkNorm (a.num + b.num) a.den
  else mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def mul (a b : Q) : Q :=
  if a.num == 0 || b.num == 0 then zero
  else mkNorm (a.num * b.num) (a.den * b.den)

end Q

def uSqNum : Int := 11286249561 * 11286249561
def uSqDen : Nat := 50000000000 * 50000000000
def uSqQ : Q := ⟨uSqNum, uSqDen⟩

def rawLowerOK : RawCharge → Bool
  | .weightedArea _ w _ _ es =>
      es.all fun e =>
        if e.wDen == 0 then decide (e.coef ≤ 0)
        else decide (e.coef * (e.wDen : Int) ≤ 4 * (w : Int) * e.wNum)
  | .mixedArea _ w _ _ as =>
      as.all fun a =>
        decide (a.part ≤ w) &&
          if a.wDen == 0 then decide (a.coef ≤ 0)
          else decide (a.coef * (a.wDen : Int) ≤ 4 * a.wNum * (a.part : Int))
  | .equalPair _ _ _ x y _ => decide (0 ≤ x + y)
  | .face _ _ _ x y z _ => decide (0 ≤ x + y + z)
  | .lowerArea _ _ bn bd =>
      if bd == 0 then true
      else decide (bn * 1000000 ≤ 3036372 * (bd : Int))
  | _ => true

def rawAdjPriceSum : List RawAdj → Q
  | [] => Q.zero
  | a :: as => Q.add (Q.mkNorm ((a.part : Int) * a.aNum) a.aDen) (rawAdjPriceSum as)

def rawBudgetSplit : List RawCharge → Q × Q
  | [] => (Q.zero, Q.zero)
  | q :: qs =>
      let (nonU, withU) := rawBudgetSplit qs
      match q with
      | .rod _ _ w cn cd => (nonU, Q.add (Q.mkNorm ((w : Int) * cn * cn) (cd * cd)) withU)
      | .equalPair _ _ _ x y f => (nonU, Q.add ⟨(f : Int) * (x + y), 1⟩ withU)
      | .face _ _ _ x y z f => (nonU, Q.add ⟨(f : Int) * (x + y + z), 1⟩ withU)
      | .winding arcs w =>
          (Q.add (Q.mkNorm (-(5 * (w : Int) * (317721 - (arcs.length : Int) * 19))) 100000) nonU, withU)
      | .lowerNorm _ w fn fd => (Q.add (Q.mkNorm (-((w : Int) * fn)) fd) nonU, withU)
      | .upperNorm _ w cn cd => (nonU, Q.add (Q.mkNorm ((w : Int) * cn) cd) withU)
      | .diagonal _ w => (Q.add ⟨w, 1⟩ nonU, withU)
      | .upperArea _ w cn cd => (nonU, Q.add (Q.mkNorm ((w : Int) * cn) cd) withU)
      | .mixedArea _ w cn cd as =>
          (nonU, Q.add (Q.add (Q.mkNorm ((w : Int) * cn) cd) (rawAdjPriceSum as)) withU)
      | .weightedArea _ w cn cd _ => (nonU, Q.add (Q.mkNorm ((w : Int) * cn) cd) withU)
      | .lowerArea _ w bn bd => (Q.add (Q.mkNorm (-((w : Int) * bn)) bd) nonU, withU)

def rawBudgetTotal (qs : List RawCharge) : Q :=
  let (nonU, withU) := rawBudgetSplit qs
  Q.add nonU (Q.mul withU uSqQ)

def rawTurns (arcs : List RawArc) (c : Int) : List (UInt8 × Nat × Nat × Int) :=
  arcs.map fun a => (2, a.i.val, a.j.val, -2 * (-c * a.sign))

def rawChords (arcs : List RawArc) (w : Int) : List (UInt8 × Nat × Nat × Int) :=
  arcs.map fun a => (1, a.i.val, a.j.val, w)

def rawChargeTerms : RawCharge → List (UInt8 × Nat × Nat × Int)
  | .rod i j w _ _ => [(1, i.val, j.val, 4 * (w : Int))]
  | .equalPair h i j x y f =>
      [(1, h.val, i.val, 4 * (f : Int) * x), (1, h.val, j.val, 4 * (f : Int) * y)]
  | .face a b c x y z f =>
      let t := x + y + z
      [(1, a.val, b.val, (4 * (f : Int) * x * y) / t),
       (1, b.val, c.val, (4 * (f : Int) * y * z) / t),
       (1, a.val, c.val, (4 * (f : Int) * x * z) / t)]
  | .winding arcs w => rawTurns arcs (-(5 * (w : Int))) ++ rawChords arcs (-(w : Int))
  | .lowerNorm i w _ _ => [(0, i.val, 0, -(4 * (w : Int)))]
  | .upperNorm i w _ _ => [(0, i.val, 0, 4 * (w : Int))]
  | .diagonal i w => [(0, i.val, 0, 4 * w)]
  | .upperArea arcs w _ _ => rawTurns arcs (w : Int)
  | .mixedArea arcs w _ _ as => rawTurns arcs (w : Int) ++ as.map fun a => (1, a.i.val, a.j.val, a.coef)
  | .weightedArea arcs w _ _ es => rawTurns arcs (w : Int) ++ es.map fun e => (1, e.i.val, e.j.val, e.coef)
  | .lowerArea arcs w _ _ => rawTurns arcs (-(w : Int))

def markUsedSites (ts : List (UInt8 × Nat × Nat × Int)) (acc : Array Bool) : Array Bool :=
  match ts with
  | [] => acc
  | (tag, a, b, _) :: rest =>
      let acc1 := if ha : a < acc.size then acc.set a true else acc
      let acc2 := if tag == 0 then acc1 else if hb : b < acc1.size then acc1.set b true else acc1
      markUsedSites rest acc2

def buildIdxMap (support : List Nat) (pos : Nat) (acc : Array Nat) : Array Nat :=
  match support with
  | [] => acc
  | s :: rest =>
      let acc' := if hs : s < acc.size then acc.set s pos else acc
      buildIdxMap rest (pos + 1) acc'

def compressRawTerms (idxMap : Array Nat) (ts : List (UInt8 × Nat × Nat × Int)) :
    List (UInt8 × Nat × Nat × Int × Nat) :=
  ts.map fun (tag, a, b, w) =>
    if tag == 0 then (0, idxMap.getD a 0, 0, w, 1)
    else (tag, idxMap.getD a 0, idxMap.getD b 0, w, 1)

def buildAdjMask (n : Nat) (ts : List (UInt8 × Nat × Nat × Int × Nat))
    (adj : Array Nat) (usedMask : Nat) : Array Nat × Nat :=
  match ts with
  | [] => (adj, usedMask)
  | (tag, a, b, _, _) :: rest =>
    let used1 := if a < n then usedMask ||| (1 <<< a) else usedMask
    if tag != 0 && a < n && b < n then
      let used2 := used1 ||| (1 <<< b)
      if a != b then
        let adj1 := if ha : a < adj.size then adj.set a (adj[a] ||| (1 <<< b)) else adj
        let adj2 := if hb : b < adj1.size then adj1.set b (adj1[b] ||| (1 <<< a)) else adj1
        buildAdjMask n rest adj2 used2
      else
        buildAdjMask n rest adj used2
    else
      buildAdjMask n rest adj used1

def pickMinDeg (adj : Array Nat) (rem : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, bestV, _ => bestV
  | fuel + 1, scan, bestV, bestDeg =>
    if scan == 0 || bestDeg == 0 then bestV
    else
      let v := scan.log2
      let d := popCap bestDeg (adj.getD v 0 &&& rem)
      if d < bestDeg then pickMinDeg adj rem fuel (dropHigh scan) v d
      else pickMinDeg adj rem fuel (dropHigh scan) bestV bestDeg

def fillInMask (adj : Array Nat) (nb : Nat) : Nat → Nat → Array Nat
  | 0, _ => adj
  | fuel + 1, mask =>
    if mask == 0 then adj
    else
      let u := mask.log2
      let adj' := if hu : u < adj.size then
        adj.set u (clearBits (adj[u] ||| nb) (1 <<< u))
      else adj
      fillInMask adj' nb fuel (dropHigh mask)

def minDegLoop (n : Nat) (adj : Array Nat) (rem : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc.reverse
  | fuel + 1, acc =>
    if rem == 0 then acc.reverse
    else
      let v := pickMinDeg adj rem n rem rem.log2 (n + 1)
      let bit := 1 <<< v
      if (rem &&& bit) == 0 then acc.reverse
      else
        let nb := adj.getD v 0 &&& rem
        let rem' := clearBits rem bit
        let adj' := fillInMask adj nb n nb
        minDegLoop n adj' rem' fuel (v :: acc)

@[noinline] def minDegOrder (n : Nat) (ts : List (UInt8 × Nat × Nat × Int × Nat)) : List Nat :=
  let (adj, usedMask) := buildAdjMask n ts (Array.replicate n 0) 0
  minDegLoop n adj usedMask n []

def buildAdjMaskInt (n : Nat) (ts : List (UInt8 × Nat × Nat × Int))
    (adj : Array Nat) (usedMask : Nat) : Array Nat × Nat :=
  match ts with
  | [] => (adj, usedMask)
  | (tag, a, b, _) :: rest =>
    let used1 := if a < n then usedMask ||| (1 <<< a) else usedMask
    if tag != 0 && a < n && b < n then
      let used2 := used1 ||| (1 <<< b)
      if a != b then
        let adj1 := if ha : a < adj.size then adj.set a (adj[a] ||| (1 <<< b)) else adj
        let adj2 := if hb : b < adj1.size then adj1.set b (adj1[b] ||| (1 <<< a)) else adj1
        buildAdjMaskInt n rest adj2 used2
      else
        buildAdjMaskInt n rest adj used2
    else
      buildAdjMaskInt n rest adj used1

def minDegOrderInt (n : Nat) (ts : List (UInt8 × Nat × Nat × Int)) : List Nat :=
  let (adj, usedMask) := buildAdjMaskInt n ts (Array.replicate n 0) 0
  minDegLoop n adj usedMask n []

def checkRawSchurWithOrder (support : List Nat) (ts : List (UInt8 × Nat × Nat × Int)) : Bool :=
  let idxMap := buildIdxMap support 0 (Array.replicate 86 0)
  let compressed := compressRawTerms idxMap ts
  runSchurFast support.length 0 (buildSchurTables support.length (2 ^ 32) compressed)

def checkRawSchur (charges : List RawCharge) : Bool :=
  let ts := charges.flatMap rawChargeTerms
  let ord := minDegOrderInt 86 ts
  if checkRawSchurWithOrder ord ts then true
  else
    let used := markUsedSites ts (Array.replicate 86 false)
    let support := (List.range 86).filter fun i => used.getD i false
    checkRawSchurWithOrder support ts

def checkRawPriceRow (r : RawPriceRow) : Bool :=
  decide ((rawBudgetTotal r.charges).num < 0) &&
    r.charges.all rawLowerOK &&
    checkRawSchur r.charges

@[noinline] def acceptsRawPriceValues (values : Array Int) (ks : List Nat) : Bool :=
  match decodeRawPriceRows values with
  | none => false
  | some rows => decide (rows.map RawPriceRow.key = ks) && rows.all checkRawPriceRow

/-! ### 6. Pure-`Init` `PortBalance.agrees` kernel -/

@[inline] def rawArcKey (a : RawArc) : Nat :=
  if a.i.val ≤ a.j.val then a.i.val * 86 + a.j.val else a.j.val * 86 + a.i.val

@[inline] def rawArcSign (a : RawArc) : Int :=
  if a.i.val ≤ a.j.val then a.sign else -a.sign

def accumArcs (l : List RawArc) (mult : Int) (acc : Array Int) : Array Int :=
  match l with
  | [] => acc
  | a :: rest =>
    let k := rawArcKey a
    let acc' := if h : k < acc.size then acc.set k (acc[k] + mult * rawArcSign a) else acc
    accumArcs rest mult acc'

@[noinline] def portBalanceAgreesRaw (left right : List RawArc) : Bool :=
  let acc := accumArcs right (-1) (accumArcs left 1 (Array.replicate 7396 0))
  (left ++ right).all fun a => acc.getD (rawArcKey a) 0 == 0

/-! ### 7. Pure-`Init` shared geometry helpers & `AnnularCheck` kernel -/

@[inline] def rawSite (i : Nat) : Fin 86 :=
  ⟨i % 86, Nat.mod_lt _ (by decide)⟩

def rawCycle (off n : Nat) : List RawArc :=
  (List.range n).map fun i => ⟨rawSite (off + i), rawSite (off + (i + 1) % n), 1⟩

@[inline] def rawRatEq (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Bool :=
  if d1 == 0 then n2 == 0 else n1 * (d2 : Int) == n2 * (d1 : Int)

def rawAscii (s : String) : Nat :=
  s.toList.foldl (fun n c => 256 * n + c.toNat) 0

def annularBase (fmt key : Nat) : Bool :=
  match fmt with
  | 0 => true
  | 1 => decide (rawAscii "nine_shell_" * 256 ^ 9 ≤ key)
  | _ => key % 256 ^ 6 == rawAscii ":base:"

def annularStem (fmt key : Nat) : Nat :=
  match fmt with
  | 0 => key
  | 1 => key - rawAscii "nine_shell_" * 256 ^ 9
  | _ => key / 256 ^ 6

@[inline] def wordDigit (k key i : Nat) : Nat :=
  key / 256 ^ (k - 1 - i) % 256 - 48

def rawAnnularStrip (b k i inc gi : Nat) : List (Nat × Nat × Nat) :=
  ((List.range gi).map fun j =>
    (b + (inc + j) % b, b + (inc + (j + 1)) % b, 2 * b + i % k)) ++
  [(2 * b + i % k, b + (inc + gi) % b, 2 * b + (i + 1) % k)]

def rawAnnularFacesAux (b k : Nat) (st : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, _, _, acc => acc
  | rem + 1, i, inc, acc =>
    let gi := wordDigit k st i
    rawAnnularFacesAux b k st rem (i + 1) (inc + gi) (acc ++ rawAnnularStrip b k i inc gi)

def rawAnnularFaces (b k st : Nat) : Array (Nat × Nat × Nat) :=
  (rawAnnularFacesAux b k st k 0 0 []).toArray

def rawAnnularRod (b k : Nat) (faces : Array (Nat × Nat × Nat)) (a c : Nat) : Bool :=
  (a < b && (c == b + a || c == b + (a + 1) % b)) ||
  (2 * b + k ≤ a &&
    match faces[a - (2 * b + k)]? with
    | some (x, y, z) => c == x || c == y || c == z
    | none => false)

def checkRawAnnularCharge (b k : Nat) (faces : Array (Nat × Nat × Nat))
    (cyc0 cycb cyc2b : List RawArc) : RawCharge → Bool
  | .rod a c _ cn cd => rawRatEq cn cd 1 1 && rawAnnularRod b k faces a.val c.val
  | .diagonal a _ => decide (a.val < b)
  | .lowerArea arcs _ _ _ => arcs == cyc0
  | .upperArea arcs _ cn cd =>
      (arcs == cycb && rawRatEq cn cd ((54 - (b : Int)) * 129903810568) 100000000000) ||
      (arcs == cyc2b && rawRatEq cn cd ((54 - 2 * (b : Int) - (k : Int)) * 129903810568) 100000000000)
  | _ => false

def checkRawAnnularRow (b k fmt : Nat) (cyc0 cycb cyc2b : List RawArc) (r : RawPriceRow) : Bool :=
  if !(annularBase fmt r.key) then true
  else
    let faces := rawAnnularFaces b k (annularStem fmt r.key)
    r.charges.all (checkRawAnnularCharge b k faces cyc0 cycb cyc2b)

@[noinline] def checkAnnularBlockPayload (b k fmt size : Nat) (encoded : String) : Option Bool := do
  let values ← decodeCompact size encoded
  if values.getD 0 0 != -1 then none
  else
    let rows ← decodeRawPriceRows values
    let cyc0 := rawCycle 0 b
    let cycb := rawCycle b b
    let cyc2b := rawCycle (2 * b) k
    some (rows.all (checkRawAnnularRow b k fmt cyc0 cycb cyc2b))

/-! ### 8. Pure-`Init` `MarkedRing`, `PaidPorts`, `SinglePaid`, and `SingleEar` kernels -/

def rawPolygon (l : List (Fin 86)) : List RawArc :=
  let a := l.toArray
  let n := a.size
  (List.range n).map fun i => ⟨a.getD i ⟨0, by decide⟩, a.getD ((i + 1) % n) ⟨0, by decide⟩, 1⟩

def rawTriangles (x : Fin 86) (s : List (Fin 86 × Fin 86)) : List RawArc :=
  s.flatMap fun e => [⟨e.1, e.2, 1⟩, ⟨e.2, x, 1⟩, ⟨x, e.1, 1⟩]

def rawMinus (a b c : Fin 86) : List RawArc :=
  [⟨a, b, -1⟩, ⟨b, c, -1⟩, ⟨c, a, -1⟩]

def rawTrace (a b c : Fin 86) : List RawArc :=
  [⟨a, b, 1⟩, ⟨b, c, 1⟩, ⟨c, a, 1⟩]

def rawWeakFacesAux (k : Nat) : List Nat → Nat → Nat → List (Fin 86 × Fin 86 × Fin 86)
  | [], _, _ => []
  | d :: rest, j, acc =>
    let acc' := acc + d
    (rawSite (32 + j), rawSite (16 + acc' % 16), rawSite (32 + (j + 1) % k)) ::
      rawWeakFacesAux k rest (j + 1) acc'

def rawWeakFaces (w : List Nat) : List (Fin 86 × Fin 86 × Fin 86) :=
  rawWeakFacesAux w.length w 0 0

def rawTangentMatch (k : Nat) (wn : Int) (wd : Nat) (an : Int) (ad : Nat) :
    Nat → List RawAdj → Bool
  | _, [] => true
  | j, x :: rest =>
    x.i == rawSite (32 + j) &&
    x.j == rawSite (32 + (j + 1) % k) &&
    rawRatEq x.wNum x.wDen wn wd &&
    rawRatEq x.aNum x.aDen an ad &&
    rawTangentMatch k wn wd an ad (j + 1) rest

def rawTangentAccepts (k : Nat) (cyc32 : List RawArc) : RawCharge → Bool
  | .mixedArea arcs _ cn cd ex =>
    arcs == cyc32 &&
    rawRatEq cn cd ((22 - (k : Int)) * 129903810568) 100000000000 &&
    ex.length == k &&
    (rawTangentMatch k (-9) 32 (-62403810568) 100000000000 0 ex ||
     rawTangentMatch k (-1) 12 (-348557158520) 1500000000000 0 ex ||
     rawTangentMatch k 9 80 2356252313080 6500000000000 0 ex)
  | _ => false

def rawWeakAccepts (k : Nat) (cyc0 cyc16 cyc32 : List RawArc)
    (weakFaces : List (Fin 86 × Fin 86 × Fin 86)) : RawCharge → Bool
  | .equalPair h x y _ _ _ =>
    h.val < 16 && x.val == 16 + h.val && y.val == 16 + (h.val + 1) % 16
  | .diagonal h _ => decide (h.val < 16)
  | .face a b c _ _ _ _ => weakFaces.contains (a, b, c)
  | .upperArea arcs _ cn cd =>
    (arcs == cyc16 && rawRatEq cn cd 4909344801584 100000000000) ||
    (arcs == cyc32 && rawRatEq cn cd ((22 - (k : Int)) * 129903810568) 100000000000)
  | .winding arcs _ => arcs == cyc0
  | _ => false

def rawSlotsAux : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | d :: rest, i => ((List.range d).map (i, ·)) ++ rawSlotsAux rest (i + 1)

def rawSlots (w : List Nat) : Array (Nat × Nat) :=
  (rawSlotsAux w 0).toArray

def rawPrefixSums (w : List Nat) : Array Nat :=
  let rec go : List Nat → Nat → Array Nat → Array Nat
    | [], _, acc => acc
    | d :: rest, s, acc => go rest (s + d) (acc.push s)
  go w 0 (Array.mkEmpty w.length)

def rawCoversSlots (w : List Nat) (slots : Array (Nat × Nat)) : Bool :=
  let wa := w.toArray
  let pref := rawPrefixSums w
  (List.range 16).all fun a =>
    let t := slots.getD a (0, 0)
    t.1 < wa.size && t.2 < wa.getD t.1 0 && (pref.getD t.1 0 + t.2) % 16 == a

def rawMarkedFaces (slots : Array (Nat × Nat)) : List (Fin 86 × Fin 86 × Fin 86) :=
  (List.range 16).map fun j =>
    (rawSite (16 + j), rawSite (16 + (j + 1) % 16), rawSite (32 + (slots.getD j (0, 0)).1))

def rawBandArcs (cyc16 : List RawArc) (slots : Array (Nat × Nat)) : List RawArc :=
  cyc16 ++ ((List.range 16).flatMap fun j =>
    rawMinus (rawSite (16 + j)) (rawSite (16 + (j + 1) % 16)) (rawSite (32 + (slots.getD j (0, 0)).1)))

def rawMarkedAllowed (k : Nat) (cyc0 cyc16 cyc32 band : List RawArc)
    (weakFaces markedFaces : List (Fin 86 × Fin 86 × Fin 86)) (q : RawCharge) : Bool :=
  rawTangentAccepts k cyc32 q ||
  rawWeakAccepts k cyc0 cyc16 cyc32 weakFaces q ||
  match q with
  | .face a b c _ _ _ _ => markedFaces.contains (a, b, c)
  | .upperArea arcs _ cn cd => arcs == band && rawRatEq cn cd (22 * 129903810568) 100000000000
  | _ => false

def rawDecodePortKey (k key : Nat) : Option (List Nat × Nat × Nat) :=
  let d := key % 256 - 48
  if !(d == 2 || d == 3 || d == 4) then none
  else
    let two := key / 256 ^ 2 % 256 == 49
    let m := if two then 2 else 1
    let i := if two then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48
    let head := key / 256 ^ (m + 4)
    if i < k then
      let kind := (d - 2) % 3
      let w := (List.range k).map fun j => head / 256 ^ (k - j) % 256 - 48
      let label := if d == 2 then "ear" else "fan"
      let digits := w.foldl (fun n t => 256 * n + (48 + t)) (rawAscii "port:")
      if key == (((digits * 256 + 110) * 256 ^ 3 + rawAscii label) * 256 ^ m + rawAscii (toString i)) * 256 + (48 + d)
        then some (w, i, kind) else none
    else none

def listNodupNat : List Nat → Bool
  | [] => true
  | x :: rest => !(rest.contains x) && listNodupNat rest

def rawPortRow (k : Nat) (cyc0 cyc16 cyc32 : List RawArc) (r : RawPriceRow) :
    Option (List Nat × Nat × Nat) := do
  let (w, start, kind) ← rawDecodePortKey k r.key
  let len := if kind == 0 then 1 else kind + 2
  let steps := (List.range len).map fun j => (start + j % k) % k
  let top := if kind == 0 then rawSite (32 + (start + 2 % k) % k) else rawSite (32 + k)
  let cut :=
    if kind == 0 then
      rawPolygon (((List.range k).erase ((start + 1 % k) % k)).map fun j => rawSite (32 + j))
    else
      rawPolygon (((List.range (k - len + 1)).map fun j =>
        rawSite (32 + (start + (len + j) % k) % k)) ++ [top])
  let edges := steps.map fun j => (rawSite (32 + j), rawSite (32 + (j + 1 % k) % k))
  if !(listNodupNat steps && portBalanceAgreesRaw (cut ++ rawTriangles top edges) cyc32) then none
  else
    let slots := rawSlots w
    if !(rawCoversSlots w slots) then none
    else
      let weakFaces := rawWeakFaces w
      let markedFaces := rawMarkedFaces slots
      let band := rawBandArcs cyc16 slots
      let localFaces := steps.map fun j => (rawSite (32 + j), rawSite (32 + (j + 1 % k) % k), top)
      let ok := r.charges.all fun q =>
        let fourTip := match q with
          | .upperArea arcs _ cn cd =>
            kind == 0 && w.getD ((start + 1 % k) % k) 0 == 1 && arcs == cyc16 &&
              rawRatEq cn cd (38 * 129903810568 - 1196 * 100000000) 100000000000
          | _ => false
        let radial := match q with
          | .upperNorm a _ cn cd =>
            k == 11 && kind != 0 && a == top &&
              rawRatEq cn cd 41360948329317318025 127379429153172692721
          | _ => false
        let localHit := match q with
          | .face a b c _ _ _ _ => localFaces.contains (a, b, c)
          | .upperArea arcs _ cn cd =>
            arcs == cut && rawRatEq cn cd ((22 - (k : Int) - (len : Int)) * 129903810568) 100000000000
          | _ => false
        fourTip || radial || rawMarkedAllowed k cyc0 cyc16 cyc32 band weakFaces markedFaces q || localHit
      if ok then some (w, start, kind) else none

@[noinline] def filterPaidPortPayload (k size : Nat) (encoded : String) :
    Option (List (List Nat × Nat × Nat)) := do
  let values ← decodeCompact size encoded
  if values.getD 0 0 != -1 then none
  else
    let rows ← decodeRawPriceRows values
    let cyc0 := rawCycle 0 16
    let cyc16 := rawCycle 16 16
    let cyc32 := rawCycle 32 k
    some (rows.filterMap (rawPortRow k cyc0 cyc16 cyc32))

def rawSinglePaidProbe (cyc0 cyc16 cyc32 : List RawArc) (r : RawPriceRow) (a : Nat) :
    Option (List Nat × Nat) :=
  let suffix := rawAscii ("nd" ++ toString a)
  let modulus := 256 ^ (2 + (toString a).length)
  let stem := r.key / modulus
  if r.key % modulus != suffix || stem / 256 ^ 11 != rawAscii "single:" then none
  else
    let w := (List.range 11).map fun j => stem / 256 ^ (10 - j) % 256 - 48
    let slots := rawSlots w
    if !(rawCoversSlots w slots) then none
    else
      let weakFaces := rawWeakFaces w
      let markedFaces := rawMarkedFaces slots
      let band := rawBandArcs cyc16 slots
      let ok := r.charges.all fun q =>
        rawMarkedAllowed 11 cyc0 cyc16 cyc32 band weakFaces markedFaces q ||
        match q with
        | .upperArea arcs _ cn cd =>
          (arcs == cyc16 && rawRatEq cn cd (38 * 129903810568 - (a : Int) * 100000000) 100000000000) ||
          (arcs == cyc32 && rawRatEq cn cd (11 * 129903810568 - (a : Int) * 100000000) 100000000000) ||
          (arcs == band && rawRatEq cn cd (22 * 129903810568 - (a : Int) * 100000000) 100000000000)
        | _ => false
      if ok then some (w, a) else none

@[noinline] def filterSinglePaidPayload (size : Nat) (encoded : String) :
    Option (List (List Nat × Nat)) := do
  let values ← decodeCompact size encoded
  if values.getD 0 0 != -1 then none
  else
    let rows ← decodeRawPriceRows values
    let cyc0 := rawCycle 0 16
    let cyc16 := rawCycle 16 16
    let cyc32 := rawCycle 32 11
    let steps := [735, 1196, 1474]
    some (rows.flatMap fun r => steps.filterMap (rawSinglePaidProbe cyc0 cyc16 cyc32 r))

def rawSingleEarKey (w : List Nat) (tip : Nat) : Nat :=
  rawAscii ("ring:" ++ String.join (w.map toString) ++ "e" ++ toString tip)

def checkRawSingleEarEntry (cyc0 cyc16 : List RawArc) (w : List Nat) (mark offset : Nat)
    (r : RawPriceRow) : Bool :=
  let k := w.length
  let pref := rawPrefixSums w
  let first := pref.getD mark w.sum + offset
  let tip := (first + 1) % 16
  if r.key != rawSingleEarKey w tip then false
  else
    let cyc32 := rawCycle 32 k
    let wa := w.toArray
    let adv (i : Nat) := wa.getD i 0 - (if i == mark then 1 else 0)
    let pos (i j : Nat) := j + if i == mark && offset < j then 1 else 0
    let runAt (i : Nat) := pref.getD i w.sum
    let own (n : Nat) := rawSite (16 + n % 16)
    let sh (i : Nat) := rawSite (32 + i)
    let listing : List (Fin 86 × Fin 86 × Fin 86) :=
      (List.range k).flatMap fun i =>
        let ri := runAt i
        (List.range (adv i)).map fun j => (own (ri + pos i j), own (ri + pos i (j + 1)), sh i)
    let border : List (Fin 86 × Fin 86 × Fin 86) :=
      (List.range k).map fun i =>
        let endSum := runAt i + wa.getD i 0
        (sh i, own endSum, sh ((i + 1) % k))
    let ear := (own first, own (first + 1), own (first + 2))
    let kept := rawPolygon (((List.range 16).filter (fun j => j != tip)).map own)
    let band := kept ++ listing.flatMap (fun f => rawMinus f.1 f.2.1 f.2.2)
    let geom :=
      portBalanceAgreesRaw (kept ++ rawTrace ear.1 ear.2.1 ear.2.2) cyc16 &&
      portBalanceAgreesRaw band (cyc32 ++ border.flatMap (fun f => rawTrace f.1 f.2.1 f.2.2))
    if !geom then false
    else
      let forms := listing ++ [ear]
      let weakFaces := rawWeakFaces w
      r.charges.all fun q =>
        rawTangentAccepts k cyc32 q ||
        rawWeakAccepts k cyc0 cyc16 cyc32 weakFaces q ||
        match q with
        | .face a b c _ _ _ _ => forms.contains (a, b, c)
        | .upperArea arcs _ cn cd =>
          (arcs == kept && rawRatEq cn cd (37 * 129903810568 - 27000000000) 100000000000) ||
          (arcs == band && rawRatEq cn cd (22 * 129903810568) 100000000000)
        | _ => false

@[noinline] def checkSingleEarBundlePayload (size : Nat) (encoded : String)
    (details : List (List Nat × Nat × Nat × Nat)) : Option Bool := do
  let values ← decodeCompact size encoded
  if values.getD 0 0 != -1 then none
  else
    let rows := (← decodeRawPriceRows values).toArray
    let cyc0 := rawCycle 0 16
    let cyc16 := rawCycle 16 16
    some (details.all fun (w, mark, offset, rowIdx) =>
      match rows[rowIdx]? with
      | none => false
      | some r => checkRawSingleEarEntry cyc0 cyc16 w mark offset r)

/-! ### 9. Pure-`Init` `Patch12` (`WideCore`/`TenSearch`) and `Many13` (`ManySearch`) leaf filters -/

@[inline] def triCode (a b c : Nat) : Nat :=
  a + b * (b - 1) / 2 + c * (c - 1) * (c - 2) / 6

def buildPatchState (nv : Nat) (faceV0 faceV1 faceV2 faceBit : Array Nat) :
    List Nat → Array Nat → Nat → Array Nat × Nat
  | [], adj, pnum => (adj, pnum)
  | idx :: rest, adj, pnum =>
    let a := faceV0.getD idx 0
    let b := faceV1.getD idx 0
    let c := faceV2.getD idx 0
    let adj1 := if ha : a < adj.size then adj.set a (adj[a] ||| (1 <<< b) ||| (1 <<< c)) else adj
    let adj2 := if hb : b < adj1.size then adj1.set b (adj1[b] ||| (1 <<< a) ||| (1 <<< c)) else adj1
    let adj3 := if hc : c < adj2.size then adj2.set c (adj2[c] ||| (1 <<< a) ||| (1 <<< b)) else adj2
    buildPatchState nv faceV0 faceV1 faceV2 faceBit rest adj3 (pnum ||| faceBit.getD idx 0)

def checkPatch12DegreesLoop (adj shellAdd : Array Nat) (deepLimitMask : Nat) :
    Nat → Bool → Bool
  | 0, hasLow => hasLow
  | rem + 1, hasLow =>
    let v := 11 - rem
    let d := popCap 12 (adj.getD v 0) + shellAdd.getD v 0
    if d < 4 then false
    else if deepLimitMask.testBit v && 10 < d then false
    else checkPatch12DegreesLoop adj shellAdd deepLimitMask rem (hasLow || decide (d < 6))

def checkCliquesL (n i j common pnum : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, l =>
    if l < n then
      if common.testBit l && !(pnum.testBit (triCode i j l)) then false
      else checkCliquesL n i j common pnum rem (l + 1)
    else true

def checkCliquesJ (n i ai : Nat) (adj : Array Nat) (pnum : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, j =>
    if j < n then
      if ai.testBit j then
        let cm := ai &&& adj.getD j 0
        if checkCliquesL n i j cm pnum (n - (j + 1)) (j + 1) then
          checkCliquesJ n i ai adj pnum rem (j + 1)
        else false
      else checkCliquesJ n i ai adj pnum rem (j + 1)
    else true

def checkCliques (n : Nat) (adj : Array Nat) (pnum : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if i < n then
      if checkCliquesJ n i (adj.getD i 0) adj pnum (n - (i + 1)) (i + 1) then
        checkCliques n adj pnum rem (i + 1)
      else false
    else true

def checkPatch12Leaf (faceV0 faceV1 faceV2 faceBit fanMasks shellAdd : Array Nat)
    (deepLimitMask xsMask : Nat) (idxs : List Nat) (onValid : Nat → List Nat → Bool) : Bool :=
  if !(fanMasks.all fun fm => (xsMask &&& fm) != fm) then true
  else
    let (adj, pnum) := buildPatchState 12 faceV0 faceV1 faceV2 faceBit idxs (Array.replicate 12 0) 0
    if !(checkPatch12DegreesLoop adj shellAdd deepLimitMask 12 false && checkCliques 12 adj pnum 12 0) then true
    else onValid pnum idxs

@[noinline] def denseLoopPatch12 (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (ne nf : Nat) (faceV0 faceV1 faceV2 faceBit fanMasks shellAdd : Array Nat)
    (deepLimitMask : Nat) (onValid : Nat → List Nat → Bool) :
    Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, wait, _, xsMask, idxs =>
      (wait != 0) ||
        checkPatch12Leaf faceV0 faceV1 faceV2 faceBit fanMasks shellAdd deepLimitMask xsMask idxs onValid
  | n + 1, wait, free, xsMask, idxs =>
      if popHigh (3 * (n + 1) + 1) wait > 3 * (n + 1) then true
      else
        allBits (fun i =>
          let close := closeEdges options wait (stepEdges.getD i [])
          denseLoopPatch12 options edgeMasks stepEdges ne nf
            faceV0 faceV1 faceV2 faceBit fanMasks shellAdd deepLimitMask onValid
            n (wait ^^^ edgeMasks.getD i 0) (clearBits free (2 ^ i ||| close))
            (xsMask ||| (1 <<< i)) (i :: idxs))
          nf (branchMask options ne nf wait free)

def checkMany13RankLoop (adj : Array Nat) (deepMask : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let v := 12 - rem
    if deepMask.testBit v && popCap 13 (adj.getD v 0) < 4 then false
    else checkMany13RankLoop adj deepMask rem

def checkMany13Leaf (faceV0 faceV1 faceV2 faceBit : Array Nat) (deepMask : Nat)
    (idxs : List Nat) (onValid : List Nat → Bool) : Bool :=
  let (adj, pnum) := buildPatchState 13 faceV0 faceV1 faceV2 faceBit idxs (Array.replicate 13 0) 0
  if !(checkMany13RankLoop adj deepMask 13 && checkCliques 13 adj pnum 13 0) then true
  else onValid idxs

@[noinline] def denseLoopMany13 (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (ne nf : Nat) (faceV0 faceV1 faceV2 faceBit : Array Nat) (deepMask : Nat)
    (onValid : List Nat → Bool) : Nat → Nat → Nat → List Nat → Bool
  | 0, wait, _, idxs =>
      (wait != 0) || checkMany13Leaf faceV0 faceV1 faceV2 faceBit deepMask idxs onValid
  | n + 1, wait, free, idxs =>
      if popHigh (3 * (n + 1) + 1) wait > 3 * (n + 1) then true
      else
        allBits (fun i =>
          let close := closeEdges options wait (stepEdges.getD i [])
          denseLoopMany13 options edgeMasks stepEdges ne nf
            faceV0 faceV1 faceV2 faceBit deepMask onValid
            n (wait ^^^ edgeMasks.getD i 0) (clearBits free (2 ^ i ||| close)) (i :: idxs))
          nf (branchMask options ne nf wait free)

@[noinline] def denseSliceLoopMany13 (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (ne nf : Nat) (faceV0 faceV1 faceV2 faceBit : Array Nat) (deepMask : Nat)
    (onValid : List Nat → Bool) (parts key : Nat) :
    Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, n, wait, free, path, idxs =>
      if path % parts == key then
        denseLoopMany13 options edgeMasks stepEdges ne nf
          faceV0 faceV1 faceV2 faceBit deepMask onValid n wait free idxs
      else true
  | _ + 1, 0, wait, free, path, idxs =>
      if path % parts == key then
        denseLoopMany13 options edgeMasks stepEdges ne nf
          faceV0 faceV1 faceV2 faceBit deepMask onValid 0 wait free idxs
      else true
  | depth + 1, n + 1, wait, free, path, idxs =>
      if popHigh (3 * (n + 1) + 1) wait > 3 * (n + 1) then true
      else
        allBits (fun i =>
          let close := closeEdges options wait (stepEdges.getD i [])
          denseSliceLoopMany13 options edgeMasks stepEdges ne nf
            faceV0 faceV1 faceV2 faceBit deepMask onValid parts key depth n
            (wait ^^^ edgeMasks.getD i 0) (clearBits free (2 ^ i ||| close))
            (31 * path + i) (i :: idxs))
          nf (branchMask options ne nf wait free)

/-! ### 10. Pure-`Init` `Area.Annulus` verifier -/

def rAnnulusRow : RawParser (List Nat × Array Int) := fun a off => do
  let (word, off) ← rList rNat a off
  let (prices, off) ← rList rInt a off
  return ((word, prices.toArray), off)

def decodeAnnulusRows (values : Array Int) : Option (List (List Nat × Array Int)) := do
  let (rows, off) ← rList rAnnulusRow values 0
  if off == values.size then some rows else none

def rawAnnulusWeakCharges (word : List Nat) (prices : Array Int) : List RawCharge :=
  let k := word.length
  let base := 32 + 3 * k
  let owners := (List.range 16).flatMap fun i =>
    [.equalPair (rawSite i) (rawSite (16 + i)) (rawSite (16 + (i + 1) % 16))
       (prices.getD (2 * i) 0 + 16) (prices.getD (2 * i + 1) 0 + 16) 1,
     .diagonal (rawSite i) (prices.getD (base + i) 0 + 16)]
  let rec shellLoop : List Nat → Nat → Nat → List RawCharge
    | [], _, _ => []
    | d :: rest, j, acc =>
      let acc' := acc + d
      let p := 32 + 3 * j
      .face (rawSite (32 + j)) (rawSite (16 + acc' % 16)) (rawSite (32 + (j + 1) % k))
        (prices.getD p 0 + 16) (prices.getD (p + 1) 0 + 16) (prices.getD (p + 2) 0 + 16) 1 ::
        shellLoop rest (j + 1) acc'
  let tbase := 48 + 3 * k
  let tails : List RawCharge :=
    [.upperArea (rawCycle 16 16) (prices.getD tbase 0).toNat 4909344801584 100000000000,
     .upperArea (rawCycle 32 k) (prices.getD (tbase + 1) 0).toNat ((22 - (k : Int)) * 129903810568) 100000000000,
     .winding (rawCycle 0 16) 2000000]
  (owners ++ shellLoop word 0 0) ++ tails

def rawAnnulusLeafCharges (word : List Nat) (prices : Array Int) : List RawCharge :=
  let k := word.length
  let scale : Nat := 1000000000
  let factor : Int := 1000000000
  let base := 32 + 3 * k
  let owners := (List.range 15).flatMap fun i =>
    [.equalPair (rawSite i) (rawSite (15 + i)) (rawSite (15 + (i + 1) % 15))
       (prices.getD (2 * i) 0) (prices.getD (2 * i + 1) 0) scale,
     .diagonal (rawSite i) (factor * prices.getD (base + i) 0)]
  let rec shellLoop : List Nat → Nat → Nat → List RawCharge
    | [], _, _ => []
    | d :: rest, j, acc =>
      let acc' := acc + d
      let p := 30 + 3 * j
      .face (rawSite (30 + j)) (rawSite (15 + acc' % 15)) (rawSite (30 + (j + 1) % k))
        (prices.getD p 0) (prices.getD (p + 1) 0) (prices.getD (p + 2) 0) scale ::
        shellLoop rest (j + 1) acc'
  let p := 30 + 3 * k
  let tails : List RawCharge :=
    [.upperArea (rawCycle 15 15) (scale * (prices.getD p 0).toNat)
       (39 * 129903810568 - 162000000000) 100000000000,
     .upperArea (rawCycle 30 k) (scale * (prices.getD (p + 1) 0).toNat)
       ((22 - (k : Int)) * 129903810568) 100000000000,
     .lowerArea (rawCycle 0 15) (scale * 1000000) 3036372 1000000]
  owners ++ shellLoop word 0 0 ++ tails

def rawAnnulusPriceOk (isWeak16 : Bool) (word : List Nat) (prices : Array Int) : Bool :=
  let b : Nat := if isWeak16 then 16 else 15
  let k : Nat := word.length
  let rods : Nat := 2 * b + 3 * k
  let pad : Int := if isWeak16 then 16 else 0
  let legs : Int := ((List.range rods).map fun i => prices.getD i 0 + pad).sum
  let diag : Int := ((List.range b).map fun i =>
    (if isWeak16 then prices.getD (rods + i) 0 else prices.getD (rods + 2 + i) 0) + pad).sum
  let mu0 : Int := if isWeak16 then prices.getD (rods + b) 0 else prices.getD rods 0
  let mu1 : Int := if isWeak16 then prices.getD (rods + b + 1) 0 else prices.getD (rods + 1) 0
  let coNum : Int := if isWeak16 then 4909344801584 else 39 * 129903810568 - 162000000000
  let budNum : Int := legs * 100000000000 + coNum * mu0 + ((22 - (k : Int)) * 129903810568) * mu1
  let u2Num : Int := 127379429153172692721
  let u2Den : Int := 2500000000000000000000
  let lhsNum : Int := u2Num * budNum + diag * (100000000000 * u2Den)
  let denom : Int := if isWeak16 then 10000000 else 1000000
  let ceilNum : Int := if isWeak16 then 317417 else 3035
  let ceilDen : Int := if isWeak16 then 100000 else 1000
  decide (lhsNum * ceilDen < ceilNum * denom * (100000000000 * u2Den))

def checkRawAnnulusRow (isWeak16 : Bool) (row : List Nat × Array Int) : Bool :=
  let word := row.1
  let prices := row.2
  let k := word.length
  let valid :=
    if isWeak16 then
      let b := 32 + 3 * k
      decide (10 ≤ k ∧ k ≤ 11 ∧ word.sum = 16) &&
      word.all (fun g => decide (g ≤ 3)) &&
      decide (prices.size = b + 18 ∧ 0 ≤ prices.getD (b + 16) 0 ∧ 0 ≤ prices.getD (b + 17) 0) &&
      (List.range 16).all (fun i => decide (0 ≤ prices.getD (2 * i) 0 + prices.getD (2 * i + 1) 0 + 32)) &&
      (List.range k).all (fun j => decide (0 < prices.getD (32 + 3 * j) 0 + prices.getD (32 + 3 * j + 1) 0 + prices.getD (32 + 3 * j + 2) 0 + 48))
    else
      let p := 30 + 3 * k
      decide (10 ≤ k ∧ k ≤ 11 ∧ word.sum = 15) &&
      word.all (fun g => decide (g ≤ 3)) &&
      decide (prices.size = p + 17 ∧ 0 ≤ prices.getD p 0 ∧ 0 ≤ prices.getD (p + 1) 0) &&
      (List.range 15).all (fun i => decide (0 ≤ prices.getD (2 * i) 0 ∧ 0 ≤ prices.getD (2 * i + 1) 0)) &&
      (List.range k).all (fun j => decide (0 ≤ prices.getD (30 + 3 * j) 0 ∧ 0 ≤ prices.getD (30 + 3 * j + 1) 0 ∧ 0 ≤ prices.getD (30 + 3 * j + 2) 0))
  if !valid then false
  else if !(rawAnnulusPriceOk isWeak16 word prices) then false
  else
    let charges := if isWeak16 then rawAnnulusWeakCharges word prices else rawAnnulusLeafCharges word prices
    checkRawPriceRow ⟨0, charges⟩

@[noinline] def acceptsAnnulusPayload (isWeak16 : Bool) (size : Nat) (encoded : String)
    (words : List (List Nat)) : Bool :=
  match decodeCompact size encoded with
  | none => false
  | some values =>
    match decodeAnnulusRows values with
    | none => false
    | some rows =>
      decide (rows.map Prod.fst = words) && rows.all (checkRawAnnulusRow isWeak16)

/-! ### 11. Pure-`Init` `B17.Sectors.PriceGrid` kernels -/

def allLtGo (n : Nat) (p : Nat → Bool) (i : Nat) : Bool :=
  if i < n then
    if p i then allLtGo n p (i + 1) else false
  else true
termination_by n - i

def allLt (n : Nat) (p : Nat → Bool) : Bool := allLtGo n p 0

def anyLtGo (n : Nat) (p : Nat → Bool) (i : Nat) : Bool :=
  if i < n then
    if p i then true else anyLtGo n p (i + 1)
  else false
termination_by n - i

def anyLt (n : Nat) (p : Nat → Bool) : Bool := anyLtGo n p 0

@[noinline] def checkPriceGridOrdinary (bins : Nat) (nums : Array Int) (dens : Array Nat)
    (paths : Array Int) : Bool :=
  allLt 4 fun s =>
    allLt bins fun i =>
      allLt bins fun j =>
        let widx := (s * bins + i) * bins + j
        let wn := nums.getD widx 0
        let wd : Int := Int.ofNat (dens.getD widx 1)
        let lim := wn * 1000000
        allLt 8 fun n =>
          allLt 3 fun e =>
            if e ≤ n then
              let u := paths.getD (((9 * s + (n + 1)) * 3 + e) * bins + i) 0
              let v := paths.getD (((9 * s + n) * 3 + e) * bins + j) 0
              decide ((u - v) * wd ≤ lim)
            else true

@[noinline] def checkPriceGridJump (bins : Nat) (positions jumpData paths : Array Int) : Bool :=
  allLt 4 fun s =>
    allLt bins fun i =>
      let pi := (positions.getD i 0).toNat
      allLt bins fun j =>
        let pj := (positions.getD j 0).toNat
        let band := (((pi + pj) / 2) * 8 + min pi pj * 8 / 1024) % 8192
        let w := jumpData.getD (s * 8192 + band) 0
        allLt 8 fun n =>
          allLt 2 fun e =>
            if e ≤ n then
              let u := paths.getD (((9 * s + (n + 1)) * 3 + (e + 1)) * bins + i) 0
              let v := paths.getD (((9 * s + n) * 3 + e) * bins + j) 0
              decide (u ≤ w + v)
            else true

@[noinline] def checkPriceGridFinish (bins : Nat) (positions rootData paths : Array Int) : Bool :=
  allLt 4 fun s =>
    let span := s + 2
    let slopeNum : Int := if s == 0 then 39 else if s == 1 then 43 else if s == 2 then 23 else 18
    let slopeDen : Int := if s == 0 || s == 1 then 5 else if s == 2 then 2 else 1
    let fee : Int := 6283184 * slopeNum
    allLt 3 fun e =>
      allLt 3 fun f =>
        if e + f ≤ 2 then
          let len := 17 - span - (e + f)
          let faces := 37 - span - (e + f) - (if span ≤ 3 then 2 else 0)
          let lhs : Int := (faces : Int) * 129904 * 10 * slopeDen
          allLt bins fun i =>
            let pi := (positions.getD i 0).toNat
            let vi := paths.getD (((9 * s + len / 2) * 3 + e) * bins + i) 0
            allLt bins fun j =>
              let pj := (positions.getD j 0).toNat
              let band := (((pi + pj) / 2) * 8 + min pi pj * 8 / 1024) % 8192
              let r := rootData.getD (s * 8192 + band) 0
              let vj := paths.getD (((9 * s + (len + 1) / 2) * 3 + f) * bins + j) 0
              decide (lhs < (r + vi + vj) * slopeDen + fee)
        else true

/-! ### 12. Pure-`Init` `B17.K10.Coverage` kernel -/

@[noinline] def checkK10CoverageWord (viewsM viewsCap viewsDeg viewsMasks : Array Nat)
    (degReject : Array Bool) (digits syms srcFees srcMasks : Array Nat) : Bool :=
  let numViews := viewsM.size
  allLt numViews fun vi =>
    anyLt 10 (fun i => decide (viewsDeg.getD (vi * 10 + i) 0 + digits.getD i 0 + 1 < 4)) ||
    degReject.getD (viewsM.getD vi 0) false ||
    syms.any fun n =>
      let ff := viewsMasks.getD (vi * 20 + n) 0
      anyLt srcFees.size fun si =>
        decide (srcFees.getD si 0 ≤ viewsCap.getD vi 0) &&
          ((srcMasks.getD si 0 &&& ff) == srcMasks.getD si 0)

/-! ### 13. Pure-`Init` `CompactStream` reassembly & flat `Annulus` adapters -/

@[no_expose, noinline] def compactAssembleKeys (slots values palette keys : Array Int) (factor : Nat) :
    Option (Nat × String) := Id.run do
  let mut slots' : Array Int := Array.emptyWithCapacity slots.size
  let mut vals' : Array Int := Array.emptyWithCapacity (values.size + keys.size)
  let mut vi : Nat := 0
  let mut ki : Nat := 0
  for x in slots do
    if x == -130 then
      slots' := slots'.push (-128)
      vals' := vals'.push (keys.getD ki 0)
      ki := ki + 1
    else if x == -128 || x == -129 then
      slots' := slots'.push x
      vals' := vals'.push (values.getD vi 0)
      vi := vi + 1
    else
      slots' := slots'.push x
  if vi != values.size || ki != keys.size then
    return none
  compactAssemble slots' vals' palette factor

@[no_expose, noinline] def compactPayloadOfArray (a : Array Int) : Nat × String :=
  (compactAssemble (Array.replicate a.size (-128)) a #[] 1).getD (0, "")

@[no_expose, noinline] def checkRawAnnulusFlatRows (isWeak16 : Bool)
    (words : List (List Nat)) (flatPrices : Array Int) : Bool :=
  let rec go (off : Nat) : List (List Nat) → Bool
    | [] => off == flatPrices.size
    | word :: rest =>
      let plen := (if isWeak16 then 50 else 47) + 3 * word.length
      if off + plen ≤ flatPrices.size then
        let prices := flatPrices.extract off (off + plen)
        if checkRawAnnulusRow isWeak16 (word, prices) then
          go (off + plen) rest
        else false
      else false
  go 0 words

def annulusPayloadOfArray (isWeak16 : Bool) (scale : Int)
    (words : List (List Nat)) (flatPrices : Array Int) : Option (Nat × String) := Id.run do
  let baseOff := if isWeak16 then 50 else 47
  let expected := words.foldl (fun acc w => acc + baseOff + 3 * w.length) 0
  if flatPrices.size != expected then
    return none
  let wordInts := words.foldl (fun acc w => acc + w.length) 0
  let mut out : Array Int := Array.mkEmpty (1 + words.length * 2 + expected + wordInts)
  out := out.push (Int.ofNat words.length)
  let mut idx := 0
  for w in words do
    out := out.push (Int.ofNat w.length)
    for d in w do
      out := out.push (Int.ofNat d)
    let plen := baseOff + 3 * w.length
    out := out.push (Int.ofNat plen)
    for _ in [:plen] do
      out := out.push (flatPrices[idx]! * scale)
      idx := idx + 1
  return some (compactPayloadOfArray out)

end DiskCovering.N28.Lower.NativeKernel
