module

@[expose] public section

/-!
Pure `Init`-only computational kernels for N16 (`QuinticCoefficientFast`,
`QuinticQuarticGrouping`, `QuinticMatrixFastBinding`, `QuinticMatrixWordsCheck`,
`QuinticScalarFastBinding`, and `QuinticScalarBoundsCheck`).
Placed in its own precompiled `[[lean_lib]]` (`N16Native`) with zero
`DiskCovering` or `Mathlib` dependencies so Lake compiles only this module
to a native shared library across macOS, Linux, and Windows.
-/

namespace DiskCovering.N16.Lower.NativeKernel

/-! ### Engine 1: Quintic mode lookup and symmetric pair/quartic numerators -/

def pow5 : Array Nat :=
  #[1, 5, 25, 125, 625, 3125, 15625, 78125, 390625, 1953125, 9765625, 48828125]

def firstSign12Aux (f : Nat → Int) (n : Nat) : Int :=
  if n < 12 then
    let x := f n
    if x > 0 then 1 else if x < 0 then -1 else firstSign12Aux f (n + 1)
  else 1
termination_by 12 - n

def freqKey12Aux (f : Nat → Int) (sgn : Int) (n acc : Nat) : Nat :=
  if n < 12 then
    freqKey12Aux f sgn (n + 1) (acc + ((sgn * f n + 2).toNat) * pow5[n]!)
  else acc
termination_by 12 - n

def modeSearch (keys : Array Nat) (key lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if keys[mid]! < key then
      modeSearch keys key (mid + 1) hi
    else
      modeSearch keys key lo mid
  else lo
termination_by hi - lo

@[noinline] def modeIndexOfKey (keys idxs : Array Nat) (key : Nat) : Nat :=
  let pos := modeSearch keys key 0 2278
  if pos < 2278 && keys[pos]! == key then idxs[pos]! else 0

@[inline] def rawPairVal (i j h : Nat) : Int :=
  (if h == i then (1 : Int) else 0) - (if h == j then 1 else 0)

@[inline] def rawQuarticVal (i j k l h : Nat) : Int :=
  (if h == i then (1 : Int) else 0) + (if h == k then 1 else 0) -
    (if h == j then 1 else 0) - (if h == l then 1 else 0)

def pairFreqKey (i j : Nat) : Nat :=
  let f := rawPairVal i j
  let sgn := firstSign12Aux f 0
  freqKey12Aux f sgn 0 0

def quarticFreqKey (i j k l : Nat) : Nat :=
  let f := rawQuarticVal i j k l
  let sgn := firstSign12Aux f 0
  freqKey12Aux f sgn 0 0

@[inline] def swap2 (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

@[inline] def sort4 (i j k l : Nat) : Nat × Nat × Nat × Nat :=
  let (a, b) := swap2 i j
  let (c, d) := swap2 k l
  let (a, c) := swap2 a c
  let (b, d) := swap2 b d
  let (b, c) := swap2 b c
  (a, b, c, d)

def dot54 (wvec deltas : Array Int) (d e : Nat) (acc : Int) : Int :=
  if e < 54 then
    dot54 wvec deltas d (e + 1) (acc + wvec[e]! * deltas[e * 12 + d]!)
  else acc
termination_by 54 - e

def buildW1 (weights deltas : Array Int) : Array (Array Int) :=
  Array.ofFn (n := 12) fun a =>
    Array.ofFn (n := 54) fun e =>
      weights[e.val]! * deltas[e.val * 12 + a.val]!

def buildW2 (w1 : Array (Array Int)) (deltas : Array Int) : Array (Array (Array Int)) :=
  Array.ofFn (n := 12) fun a =>
    let wa := w1[a.val]!
    Array.ofFn (n := 12 - a.val) fun bOff =>
      let b := a.val + bOff.val
      Array.ofFn (n := 54) fun e =>
        wa[e.val]! * deltas[e.val * 12 + b]!

def buildW3 (w2 : Array (Array (Array Int))) (deltas : Array Int) :
    Array (Array (Array (Array Int))) :=
  Array.ofFn (n := 12) fun a =>
    let w2a := w2[a.val]!
    Array.ofFn (n := 12 - a.val) fun bOff =>
      let b := a.val + bOff.val
      let wab := w2a[bOff.val]!
      Array.ofFn (n := 12 - b) fun cOff =>
        let c := b + cOff.val
        Array.ofFn (n := 54) fun e =>
          wab[e.val]! * deltas[e.val * 12 + c]!

def buildPairSym (w1 : Array (Array Int)) (deltas : Array Int) : Array (Array Int) :=
  Array.ofFn (n := 12) fun a =>
    let wa := w1[a.val]!
    Array.ofFn (n := 12 - a.val) fun bOff =>
      dot54 wa deltas (a.val + bOff.val) 0 0

def buildQuarticSym (weights deltas : Array Int) :
    Array (Array (Array (Array Int))) :=
  let w1 := buildW1 weights deltas
  let w2 := buildW2 w1 deltas
  let w3 := buildW3 w2 deltas
  Array.ofFn (n := 12) fun a =>
    let w3a := w3[a.val]!
    Array.ofFn (n := 12 - a.val) fun bOff =>
      let b := a.val + bOff.val
      let w3ab := w3a[bOff.val]!
      Array.ofFn (n := 12 - b) fun cOff =>
        let c := b + cOff.val
        let wabc := w3ab[cOff.val]!
        Array.ofFn (n := 12 - c) fun dOff =>
          dot54 wabc deltas (c + dOff.val) 0 0

def pairLoopJ (keys idxs : Array Nat) (sym : Array (Array Int))
    (i j : Nat) (acc : Array Int) : Array Int :=
  if j < 12 then
    let m := modeIndexOfKey keys idxs (pairFreqKey i j)
    let (a, b) := swap2 i j
    let w := (sym[a]!)[b - a]!
    pairLoopJ keys idxs sym i (j + 1) (acc.set! m (acc[m]! + w))
  else acc
termination_by 12 - j

def pairLoopI (keys idxs : Array Nat) (sym : Array (Array Int))
    (i : Nat) (acc : Array Int) : Array Int :=
  if i < 12 then
    pairLoopI keys idxs sym (i + 1) (pairLoopJ keys idxs sym i 0 acc)
  else acc
termination_by 12 - i

@[noinline] def pairNumeratorsNative (weights deltas : Array Int)
    (keys idxs : Array Nat) : Array Int :=
  let w1 := buildW1 weights deltas
  let sym := buildPairSym w1 deltas
  pairLoopI keys idxs sym 0 (Array.replicate 2278 0)

def quarticLoopL (keys idxs : Array Nat) (sym : Array (Array (Array (Array Int))))
    (i j k l : Nat) (acc : Array Int) : Array Int :=
  if l < 12 then
    let m := modeIndexOfKey keys idxs (quarticFreqKey i j k l)
    let (a, b, c, d) := sort4 i j k l
    let w := (((sym[a]!)[b - a]!)[c - b]!)[d - c]!
    quarticLoopL keys idxs sym i j k (l + 1) (acc.set! m (acc[m]! + w))
  else acc
termination_by 12 - l

def quarticLoopK (keys idxs : Array Nat) (sym : Array (Array (Array (Array Int))))
    (i j k : Nat) (acc : Array Int) : Array Int :=
  if k < 12 then
    quarticLoopK keys idxs sym i j (k + 1) (quarticLoopL keys idxs sym i j k 0 acc)
  else acc
termination_by 12 - k

def quarticLoopJ (keys idxs : Array Nat) (sym : Array (Array (Array (Array Int))))
    (i j : Nat) (acc : Array Int) : Array Int :=
  if j < 12 then
    quarticLoopJ keys idxs sym i (j + 1) (quarticLoopK keys idxs sym i j 0 acc)
  else acc
termination_by 12 - j

def quarticLoopI (keys idxs : Array Nat) (sym : Array (Array (Array (Array Int))))
    (i : Nat) (acc : Array Int) : Array Int :=
  if i < 12 then
    quarticLoopI keys idxs sym (i + 1) (quarticLoopJ keys idxs sym i 0 acc)
  else acc
termination_by 12 - i

@[noinline] def quarticNumeratorsNative (weights deltas : Array Int)
    (keys idxs : Array Nat) : Array Int :=
  let sym := buildQuarticSym weights deltas
  quarticLoopI keys idxs sym 0 (Array.replicate 2278 0)

@[noinline] def quarticModeIndicesNative (keys idxs : Array Nat) : Array Nat :=
  Array.ofFn (n := 20736) fun n =>
    let i := n.val / 1728
    let r1 := n.val % 1728
    let j := r1 / 144
    let r2 := r1 % 144
    let k := r2 / 12
    let l := r2 % 12
    modeIndexOfKey keys idxs (quarticFreqKey i j k l)

/-! ### Engine 2: Sparse native evaluator for `fastMatrixWords` and word check -/

def boundsOff : Nat := 41220
def scalarOff : Nat := 41274
def indexOff : Nat := 52329

@[inline] def wAt (words : Array Int) (n : Nat) : Int :=
  words[n + 7]!

@[inline] def maskCount5 (mask i0 i1 i2 i3 i4 : Nat) : Nat :=
  ((mask >>> i0) &&& 1) +
  ((mask >>> i1) &&& 1) +
  ((mask >>> i2) &&& 1) +
  ((mask >>> i3) &&& 1) +
  ((mask >>> i4) &&& 1)

structure ModeRec where
  r36 : Nat
  posMask : Nat
  negMask : Nat
  u : Int
  v : Int
  rem1e8 : Int
  nz : Array (Nat × Int)
  deriving Inhabited

def collectNz (words : Array Int) (mb d : Nat) (acc : Array (Nat × Int)) : Array (Nat × Int) :=
  if d < 11 then
    let f := wAt words (mb + 7 + d)
    let acc' := if f == 0 then acc else acc.push (d, f)
    collectNz words mb (d + 1) acc'
  else acc
termination_by 11 - d

def buildModeRecs (words : Array Int) : Array ModeRec :=
  Array.ofFn (n := 2278) fun m =>
    let mb := 216 + 18 * m.val
    { r36 := (wAt words mb).toNat * 36
      posMask := (wAt words (mb + 1)).toNat
      negMask := (wAt words (mb + 2)).toNat
      u := wAt words (mb + 3)
      v := wAt words (mb + 4)
      rem1e8 := wAt words (mb + 5) * 100000000
      nz := collectNz words mb 0 (Array.mkEmpty 4) }

def addModeRecJ (acc : Array Int) (cfi : Int) (rowOff : Nat)
    (nz : Array (Nat × Int)) (pj : Nat) : Array Int :=
  if h : pj < nz.size then
    let (j, fj) := nz[pj]
    let ij := rowOff + j
    let cur := acc[ij]!
    addModeRecJ (acc.set! ij (cur + cfi * fj)) cfi rowOff nz (pj + 1)
  else acc
termination_by nz.size - pj

def addModeRecI (acc : Array Int) (coeff : Int)
    (nz : Array (Nat × Int)) (pi : Nat) : Array Int :=
  if h : pi < nz.size then
    let (i, fi) := nz[pi]
    let acc' := addModeRecJ acc (coeff * fi) (i * 11) nz 0
    addModeRecI acc' coeff nz (pi + 1)
  else acc
termination_by nz.size - pi

def fastBlockLoop (words : Array Int) (recs : Array ModeRec)
    (i0 i1 i2 i3 i4 m : Nat) (acc : Array Int) : Array Int :=
  if m < 2278 then
    let mr := recs[m]!
    let p := maskCount5 mr.posMask i0 i1 i2 i3 i4
    let q := maskCount5 mr.negMask i0 i1 i2 i3 i4
    let tbl := 2 * (mr.r36 + p * 6 + q)
    let coeff := mr.u * wAt words tbl + mr.v * wAt words (tbl + 1) - mr.rem1e8
    fastBlockLoop words recs i0 i1 i2 i3 i4 (m + 1) (addModeRecI acc coeff mr.nz 0)
  else acc
termination_by 2278 - m

def diagSubLoop (i : Nat) (acc : Array Int) : Array Int :=
  if i < 11 then
    let k := i * 11 + i
    let cur := acc[k]!
    diagSubLoop (i + 1) (acc.set! k (cur - 10000000000000))
  else acc
termination_by 11 - i

def fastBlockNativeWithRecs (words : Array Int) (recs : Array ModeRec) (b : Nat) : Array Int :=
  let base := indexOff + 5 * b
  let i0 := (wAt words base).toNat
  let i1 := (wAt words (base + 1)).toNat
  let i2 := (wAt words (base + 2)).toNat
  let i3 := (wAt words (base + 3)).toNat
  let i4 := (wAt words (base + 4)).toNat
  let acc := fastBlockLoop words recs i0 i1 i2 i3 i4 0 (Array.replicate 121 0)
  diagSubLoop 0 acc

def copyBlockLoop (b k : Nat) (block acc : Array Int) : Array Int :=
  if k < 121 then
    copyBlockLoop b (k + 1) block (acc.set! (b * 121 + k) block[k]!)
  else acc
termination_by 121 - k

def fastMatrixWordsLoop (words : Array Int) (recs : Array ModeRec)
    (b : Nat) (acc : Array Int) : Array Int :=
  if b < 4368 then
    let block := fastBlockNativeWithRecs words recs b
    fastMatrixWordsLoop words recs (b + 1) (copyBlockLoop b 0 block acc)
  else acc
termination_by 4368 - b

@[noinline] def fastMatrixWordsNative (words : Array Int) : Array Int :=
  let recs := buildModeRecs words
  fastMatrixWordsLoop words recs 0 (Array.replicate (4368 * 121) 0)

@[inline] def upperIdx (i j : Nat) : Nat :=
  let col := max i j
  let row := min i j
  col * (col + 1) / 2 + row

def checkBlockEntriesJ (fastArr upper : Array Int) (bOff i j : Nat) : Bool :=
  if j < 11 then
    if fastArr[bOff + (i * 11 + j)]! == upper[upperIdx i j]! then
      checkBlockEntriesJ fastArr upper bOff i (j + 1)
    else false
  else true
termination_by 11 - j

def checkBlockEntriesI (fastArr upper : Array Int) (bOff i : Nat) : Bool :=
  if i < 11 then
    if checkBlockEntriesJ fastArr upper bOff i 0 then
      checkBlockEntriesI fastArr upper bOff (i + 1)
    else false
  else true
termination_by 11 - i

def checkAllBlocksLoop (fastArr : Array Int) (expectedUpper : Array (Array Int)) (b : Nat) : Bool :=
  if b < 4368 then
    if checkBlockEntriesI fastArr expectedUpper[b]! (b * 121) 0 then
      checkAllBlocksLoop fastArr expectedUpper (b + 1)
    else false
  else true
termination_by 4368 - b

@[noinline] def checkMatrixWordsNative (words : Array Int)
    (expectedUpper : Array (Array Int)) : Bool :=
  let fastArr := fastMatrixWordsNative words
  checkAllBlocksLoop fastArr expectedUpper 0

/-! ### Engine 3: Hoisted native evaluator for `allScalarBoundsCheckFast` -/

structure ScalarMeta where
  r36 : Nat
  posMask : Nat
  negMask : Nat
  deriving Inhabited

def buildScalarMeta (words : Array Int) : Array ScalarMeta :=
  Array.ofFn (n := 67) fun m =>
    let mb := scalarOff + 165 * m.val
    { r36 := (wAt words mb).toNat * 36
      posMask := (wAt words (mb + 1)).toNat
      negMask := (wAt words (mb + 2)).toNat }

def buildScalarU (words : Array Int) : Array Int :=
  Array.ofFn (n := 54 * 67) fun idx =>
    let e := idx.val / 67
    let m := idx.val % 67
    wAt words (scalarOff + 165 * m + 3 + 3 * e)

def buildScalarV (words : Array Int) : Array Int :=
  Array.ofFn (n := 54 * 67) fun idx =>
    let e := idx.val / 67
    let m := idx.val % 67
    wAt words (scalarOff + 165 * m + 4 + 3 * e)

def buildScalarRem (words : Array Int) : Array Int :=
  Array.ofFn (n := 54 * 67) fun idx =>
    let e := idx.val / 67
    let m := idx.val % 67
    wAt words (scalarOff + 165 * m + 5 + 3 * e) * 100000000

def buildScalarBounds (words : Array Int) : Array Int :=
  Array.ofFn (n := 54) fun e => wAt words (boundsOff + e.val)

def buildBlockTc (words : Array Int) (metaArr : Array ScalarMeta)
    (i0 i1 i2 i3 i4 : Nat) : Array Int :=
  Array.ofFn (n := 67) fun m =>
    let sm := metaArr[m.val]!
    let p := maskCount5 sm.posMask i0 i1 i2 i3 i4
    let q := maskCount5 sm.negMask i0 i1 i2 i3 i4
    wAt words (2 * (sm.r36 + p * 6 + q))

def buildBlockTs (words : Array Int) (metaArr : Array ScalarMeta)
    (i0 i1 i2 i3 i4 : Nat) : Array Int :=
  Array.ofFn (n := 67) fun m =>
    let sm := metaArr[m.val]!
    let p := maskCount5 sm.posMask i0 i1 i2 i3 i4
    let q := maskCount5 sm.negMask i0 i1 i2 i3 i4
    wAt words (2 * (sm.r36 + p * 6 + q) + 1)

def scalarUpperLoop (scU scV scRem tcArr tsArr : Array Int)
    (base m : Nat) (acc : Int) : Int :=
  if m < 67 then
    let term := scU[base + m]! * tcArr[m]! + scV[base + m]! * tsArr[m]! + scRem[base + m]!
    scalarUpperLoop scU scV scRem tcArr tsArr base (m + 1) (acc + term)
  else acc
termination_by 67 - m

def scalarLoopE (scU scV scRem bounds tcArr tsArr : Array Int) (e : Nat) : Bool :=
  if e < 54 then
    if decide (scalarUpperLoop scU scV scRem tcArr tsArr (e * 67) 0 0 ≤ bounds[e]!) then
      scalarLoopE scU scV scRem bounds tcArr tsArr (e + 1)
    else false
  else true
termination_by 54 - e

def scalarLoopB (words : Array Int) (metaArr : Array ScalarMeta)
    (scU scV scRem bounds : Array Int) (b : Nat) : Bool :=
  if b < 4368 then
    let base := indexOff + 5 * b
    let i0 := (wAt words base).toNat
    let i1 := (wAt words (base + 1)).toNat
    let i2 := (wAt words (base + 2)).toNat
    let i3 := (wAt words (base + 3)).toNat
    let i4 := (wAt words (base + 4)).toNat
    let tcArr := buildBlockTc words metaArr i0 i1 i2 i3 i4
    let tsArr := buildBlockTs words metaArr i0 i1 i2 i3 i4
    if scalarLoopE scU scV scRem bounds tcArr tsArr 0 then
      scalarLoopB words metaArr scU scV scRem bounds (b + 1)
    else false
  else true
termination_by 4368 - b

@[noinline] def allScalarBoundsCheckNative (words : Array Int) : Bool :=
  let metaArr := buildScalarMeta words
  let scU := buildScalarU words
  let scV := buildScalarV words
  let scRem := buildScalarRem words
  let bounds := buildScalarBounds words
  scalarLoopB words metaArr scU scV scRem bounds 0

end DiskCovering.N16.Lower.NativeKernel
