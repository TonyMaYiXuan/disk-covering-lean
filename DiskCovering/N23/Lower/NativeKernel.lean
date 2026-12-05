module

@[expose] public section

namespace DiskCovering.N23.Lower.NativeKernel

/-- Pure-`Init` reduced exact rational for precompiled native certificate checking.
Every constructor maintains `0 < den`. -/
structure Q where
  num : Int
  den : Nat
  deriving DecidableEq, Repr, Inhabited

def Q.zero : Q := ⟨0, 1⟩
def Q.one : Q := ⟨1, 1⟩
def Q.ofInt (z : Int) : Q := ⟨z, 1⟩
def Q.ofNat (n : Nat) : Q := ⟨(n : Int), 1⟩

def Q.norm (num : Int) (den : Nat) : Q :=
  if den == 0 then ⟨0, 1⟩
  else if num == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd num.natAbs den
    ⟨num / (g : Int), den / g⟩

def Q.neg (a : Q) : Q := ⟨-a.num, a.den⟩

def Q.add (a b : Q) : Q :=
  if a.num == 0 then b
  else if b.num == 0 then a
  else if a.den == b.den then Q.norm (a.num + b.num) a.den
  else Q.norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def Q.sub (a b : Q) : Q :=
  if b.num == 0 then a
  else if a.den == b.den then Q.norm (a.num - b.num) a.den
  else Q.norm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)

def Q.mul (a b : Q) : Q :=
  if a.num == 0 || b.num == 0 then ⟨0, 1⟩
  else Q.norm (a.num * b.num) (a.den * b.den)

def Q.div (a b : Q) : Q :=
  if a.num == 0 || b.num == 0 then ⟨0, 1⟩
  else if b.num < 0 then Q.norm (-a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else Q.norm (a.num * (b.den : Int)) (a.den * b.num.natAbs)

def Q.eqb (a b : Q) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

def Q.isPos (a : Q) : Bool := 0 < a.num
def Q.isNonneg (a : Q) : Bool := 0 ≤ a.num

/-! ### Engine 1: RoundedSchur integer star-mesh elimination -/

abbrev NatTable := Array (Array Nat)

def zeroNatTable (n : Nat) : NatTable :=
  Array.replicate n (Array.replicate n 0)

def addNatEntry (t : NatTable) (i j w : Nat) : NatTable :=
  if h : i < t.size then
    let row := t[i]
    let cur := row.getD j 0
    t.set i (row.setIfInBounds j (cur + w)) h
  else t

def addSymRod (n : Nat) (t : NatTable) (u v w : Nat) : NatTable :=
  if u < n && v < n && u != v && w != 0 then
    addNatEntry (addNatEntry t u v w) v u w
  else t

def buildInputTableAux (n : Nat) : List ((Nat × Nat) × Nat) → NatTable → NatTable
  | [], t => t
  | ((u, v), w) :: rest, t => buildInputTableAux n rest (addSymRod n t u v w)

def buildInputTable (n : Nat) (rods : List (Nat × Nat)) (weights : List Nat) : NatTable :=
  buildInputTableAux n (rods.zip weights) (zeroNatTable n)

def natRowSum (row : Array Nat) (j n acc : Nat) : Nat :=
  if j < n then
    natRowSum row (j + 1) n (acc + row.getD j 0)
  else acc
termination_by n - j

def schurElimRow (n p total : Nat) (t : NatTable) (rowP : Array Nat) (i : Nat) : Array Nat :=
  if i == p then Array.replicate n 0
  else
    let rowI := t.getD i #[]
    let wip := rowI.getD p 0
    if wip == 0 then
      Array.ofFn (n := n) fun j =>
        if j.val == p || j.val == i then 0 else rowI.getD j.val 0
    else
      Array.ofFn (n := n) fun j =>
        if j.val == p || j.val == i then 0
        else rowI.getD j.val 0 + wip * rowP.getD j.val 0 / total

def runRoundedSchur (n : Nat) : List Nat → NatTable → Option NatTable
  | [], t => some t
  | p :: ps, t =>
      if p < n then
        let rowP := t.getD p #[]
        let tot := natRowSum rowP 0 n 0
        if 0 < tot then
          let next := Array.ofFn (n := n) fun i => schurElimRow n p tot t rowP i.val
          runRoundedSchur n ps next
        else none
      else none

def tableSumAux (n i acc : Nat) (t : NatTable) : Nat :=
  if i < n then
    tableSumAux n (i + 1) (acc + natRowSum (t.getD i #[]) 0 n 0) t
  else acc
termination_by n - i

def tableSum (n : Nat) (t : NatTable) : Nat := tableSumAux n 0 0 t

def checkWellFormedRow (n i j : Nat) (t : NatTable) (rowI : Array Nat) : Bool :=
  if j < n then
    let v := rowI.getD j 0
    let ok := if i == j then v == 0 else v == (t.getD j #[]).getD i 0
    if ok then checkWellFormedRow n i (j + 1) t rowI else false
  else true
termination_by n - j

def checkWellFormedAux (n i : Nat) (t : NatTable) : Bool :=
  if i < n then
    if checkWellFormedRow n i 0 t (t.getD i #[]) then
      checkWellFormedAux n (i + 1) t
    else false
  else true
termination_by n - i

def checkWellFormed (n : Nat) (t : NatTable) : Bool := checkWellFormedAux n 0 t

def setBoolEntry (m : Array (Array Bool)) (i j : Nat) : Array (Array Bool) :=
  if h : i < m.size then
    let row := m[i]
    m.set i (row.setIfInBounds j true) h
  else m

def buildRodMaskAux (n : Nat) : List (Nat × Nat) → Array (Array Bool) → Array (Array Bool)
  | [], m => m
  | (u, v) :: rest, m =>
      let m' := if u < n && v < n then setBoolEntry (setBoolEntry m u v) v u else m
      buildRodMaskAux n rest m'

def buildRodMask (n : Nat) (rods : List (Nat × Nat)) : Array (Array Bool) :=
  buildRodMaskAux n rods (Array.replicate n (Array.replicate n false))

def checkSupportRow (n j : Nat) (rowT : Array Nat) (rowM : Array Bool) : Bool :=
  if j < n then
    if rowT.getD j 0 == 0 || rowM.getD j false then
      checkSupportRow n (j + 1) rowT rowM
    else false
  else true
termination_by n - j

def checkSupportAux (n i : Nat) (t : NatTable) (mask : Array (Array Bool)) : Bool :=
  if i < n then
    if checkSupportRow n 0 (t.getD i #[]) (mask.getD i #[]) then
      checkSupportAux n (i + 1) t mask
    else false
  else true
termination_by n - i

def checkSupport (n : Nat) (t : NatTable) (rods : List (Nat × Nat)) : Bool :=
  checkSupportAux n 0 t (buildRodMask n rods)

def checkTerminalZeroRow (n boundary i j : Nat) (rowI : Array Nat) : Bool :=
  if j < n then
    if (boundary ≤ i || boundary ≤ j) && rowI.getD j 0 != 0 then false
    else checkTerminalZeroRow n boundary i (j + 1) rowI
  else true
termination_by n - j

def checkTerminalZeroAux (n boundary i : Nat) (t : NatTable) : Bool :=
  if i < n then
    if checkTerminalZeroRow n boundary i 0 (t.getD i #[]) then
      checkTerminalZeroAux n boundary (i + 1) t
    else false
  else true
termination_by n - i

def checkTerminalZero (n boundary : Nat) (t : NatTable) : Bool :=
  checkTerminalZeroAux n boundary 0 t

/-! ### Engine 2: Exact rational LDL and Gram domination -/

abbrev QTable := Array (Array Q)

def qDotLT (rowA rowB pivs : Array Q) (j k : Nat) (acc : Q) : Q :=
  if j < k then
    let a := rowA.getD j Q.zero
    let b := rowB.getD j Q.zero
    let acc' :=
      if a.num == 0 || b.num == 0 then acc
      else Q.add acc (Q.mul (Q.mul a b) (pivs.getD j Q.zero))
    qDotLT rowA rowB pivs (j + 1) k acc'
  else acc
termination_by k - j

def ldlInitL (n : Nat) : QTable :=
  Array.ofFn (n := n) fun i =>
    Array.ofFn (n := n) fun j => if i.val == j.val then Q.one else Q.zero

def ldlStep (n : Nat) (A L : QTable) (pivs : Array Q) (k : Nat) : QTable × Array Q :=
  let rowLk := L.getD k #[]
  let piv := Q.sub ((A.getD k #[]).getD k Q.zero) (qDotLT rowLk rowLk pivs 0 k Q.zero)
  let pivs' := pivs.setIfInBounds k piv
  let L' := Array.ofFn (n := n) fun i =>
    let rowLi := L.getD i.val #[]
    if i.val < k then rowLi.setIfInBounds k Q.zero
    else if i.val == k then rowLi.setIfInBounds k Q.one
    else
      let num := Q.sub ((A.getD i.val #[]).getD k Q.zero) (qDotLT rowLi rowLk pivs 0 k Q.zero)
      rowLi.setIfInBounds k (Q.div num piv)
  (L', pivs')

def ldlRunAux (n : Nat) (A : QTable) : Nat → QTable × Array Q
  | 0 => (ldlInitL n, Array.replicate n Q.zero)
  | k + 1 =>
      if k < n then
        let st := ldlRunAux n A k
        ldlStep n A st.1 st.2 k
      else ldlRunAux n A k

def ldlFinal (n : Nat) (A : QTable) : QTable × Array Q :=
  ldlRunAux n A n

def gramDot (rowLi rowLj pivs : Array Q) (k n : Nat) (acc : Q) : Q :=
  if k < n then
    let fki := rowLi.getD k Q.zero
    let fkj := rowLj.getD k Q.zero
    let acc' :=
      if fki.num == 0 || fkj.num == 0 then acc
      else Q.add acc (Q.mul (Q.mul (pivs.getD k Q.zero) fki) fkj)
    gramDot rowLi rowLj pivs (k + 1) n acc'
  else acc
termination_by n - k

def gramCheckRow (n i j : Nat) (A L : QTable) (pivs rowAi rowLi : Array Q) : Bool :=
  if j < n then
    if Q.eqb (rowAi.getD j Q.zero) (gramDot rowLi (L.getD j #[]) pivs 0 n Q.zero) then
      gramCheckRow n i (j + 1) A L pivs rowAi rowLi
    else false
  else true
termination_by n - j

def gramCheckEntries (n i : Nat) (A L : QTable) (pivs : Array Q) : Bool :=
  if i < n then
    if gramCheckRow n i 0 A L pivs (A.getD i #[]) (L.getD i #[]) then
      gramCheckEntries n (i + 1) A L pivs
    else false
  else true
termination_by n - i

def checkPivotsNonneg (n k : Nat) (pivs : Array Q) : Bool :=
  if k < n then
    if Q.isNonneg (pivs.getD k Q.zero) then checkPivotsNonneg n (k + 1) pivs else false
  else true
termination_by n - k

def checkPivotsPos (n k : Nat) (pivs : Array Q) : Bool :=
  if k < n then
    if Q.isPos (pivs.getD k Q.zero) then checkPivotsPos n (k + 1) pivs else false
  else true
termination_by n - k

def checkUnitLowerRow (n i j : Nat) (rowLi : Array Q) : Bool :=
  if j < n then
    let ok :=
      if i == j then Q.eqb (rowLi.getD j Q.zero) Q.one
      else if i < j then (rowLi.getD j Q.zero).num == 0
      else true
    if ok then checkUnitLowerRow n i (j + 1) rowLi else false
  else true
termination_by n - j

def checkUnitLower (n i : Nat) (L : QTable) : Bool :=
  if i < n then
    if checkUnitLowerRow n i 0 (L.getD i #[]) then checkUnitLower n (i + 1) L else false
  else true
termination_by n - i

def gramCheck (n : Nat) (A : QTable) : Bool :=
  let st := ldlFinal n A
  gramCheckEntries n 0 A st.1 st.2 && checkPivotsNonneg n 0 st.2

def ldlCheck (n : Nat) (A : QTable) : Bool :=
  let st := ldlFinal n A
  checkUnitLower n 0 st.1 && gramCheckEntries n 0 A st.1 st.2 && checkPivotsPos n 0 st.2

/-! ### Engine 3: Response matrix builder for N23 AreaCertificate & Residual.Area -/

def cycleConductanceQ (b : Nat) (debit : Q) (i j : Nat) : Q :=
  let a := if (i + 1) % b == j then debit else Q.zero
  let c := if (j + 1) % b == i then debit else Q.zero
  Q.add a c

def debitedEntryQ (b : Nat) (debit : Q) (table : NatTable) (i j : Nat) : Q :=
  Q.sub (Q.ofNat ((table.getD i #[]).getD j 0)) (cycleConductanceQ b debit i j)

def debitedRowSumQ (b : Nat) (debit : Q) (table : NatTable) (i k : Nat) (acc : Q) : Q :=
  if k < b then
    debitedRowSumQ b debit table i (k + 1) (Q.add acc (debitedEntryQ b debit table i k))
  else acc
termination_by b - k

def offEntryQ (b : Nat) (quarterScale : Q) (i j : Nat) : Q :=
  let a := if (j + 1) % b == i then quarterScale else Q.zero
  let c := if (i + 1) % b == j then quarterScale else Q.zero
  Q.sub a c

def buildResponseMatrixQ (b : Nat) (scale : Nat) (debit : Q) (table : NatTable)
    (prices : Array Q) : QTable :=
  let quarterScale := Q.norm (scale : Int) 4
  let rowSums := Array.ofFn (n := b) fun i => debitedRowSumQ b debit table i.val 0 Q.zero
  Array.ofFn (n := b + b) fun r =>
    Array.ofFn (n := b + b) fun c =>
      if r.val < b then
        if c.val < b then
          let w := debitedEntryQ b debit table r.val c.val
          if r.val == c.val then
            Q.sub (Q.add (rowSums.getD r.val Q.zero) (prices.getD r.val Q.zero)) w
          else Q.neg w
        else
          offEntryQ b quarterScale r.val (c.val - b)
      else
        if c.val < b then
          offEntryQ b quarterScale c.val (r.val - b)
        else
          let ri := r.val - b
          let ci := c.val - b
          let w := debitedEntryQ b debit table ri ci
          if ri == ci then
            Q.sub (Q.add (rowSums.getD ri Q.zero) (prices.getD ri Q.zero)) w
          else Q.neg w

/-! ### Engine 4: N23 ModalMatrices prefix checker -/

def cellInt (rows : Array (Array Int)) (i j : Nat) : Int :=
  (rows.getD i #[]).getD j 0

def modalSupportsAux (modes : Array (Array Int)) (i j m : Nat) (acc : Array (Nat × Int)) :
    Array (Nat × Int) :=
  if m < 5670 then
    let row := modes.getD m #[]
    let fi := row.getD (19 + i) 0
    let fj := row.getD (19 + j) 0
    let acc' := if fi != 0 && fj != 0 then acc.push (m, fi * fj) else acc
    modalSupportsAux modes i j (m + 1) acc'
  else acc
termination_by 5670 - m

def buildModalSupports (modes : Array (Array Int)) : Array (Array (Array (Nat × Int))) :=
  Array.ofFn (n := 14) fun i =>
    Array.ofFn (n := 14) fun j =>
      modalSupportsAux modes i.val j.val 0 #[]

def modalScalarRow (row : Array Int) (pCos pSin : Array Int) (a0 a1 a2 a3 a4 a5 : Nat) : Int :=
  let c0 := row.getD (4 + a0) 0
  let c1 := row.getD (4 + a1) 0
  let c2 := row.getD (4 + a2) 0
  let c3 := row.getD (4 + a3) 0
  let c4 := row.getD (4 + a4) 0
  let c5 := row.getD (4 + a5) 0
  let pos :=
    (if c0 == 1 then 1 else 0) + (if c1 == 1 then 1 else 0) + (if c2 == 1 then 1 else 0) +
    (if c3 == 1 then 1 else 0) + (if c4 == 1 then 1 else 0) + (if c5 == 1 then 1 else 0)
  let neg :=
    (if c0 == -1 then 1 else 0) + (if c1 == -1 then 1 else 0) + (if c2 == -1 then 1 else 0) +
    (if c3 == -1 then 1 else 0) + (if c4 == -1 then 1 else 0) + (if c5 == -1 then 1 else 0)
  let cl := (row.getD 3 0).toNat
  let idx := 28 * (cl - 1) + pos * (15 - pos) / 2 + neg
  row.getD 0 0 * pCos.getD idx 0 + row.getD 1 0 * pSin.getD idx 0 - row.getD 2 0

def modalScalars (modes : Array (Array Int)) (pCos pSin : Array Int)
    (a0 a1 a2 a3 a4 a5 : Nat) : Array Int :=
  Array.ofFn (n := 5670) fun m =>
    modalScalarRow (modes.getD m.val #[]) pCos pSin a0 a1 a2 a3 a4 a5

def sumSupportEntries (scalars : Array Int) (sup : Array (Nat × Int)) (idx : Nat) (acc : Int) : Int :=
  if h : idx < sup.size then
    let p := sup[idx]
    sumSupportEntries scalars sup (idx + 1) (acc + scalars.getD p.1 0 * p.2)
  else acc
termination_by sup.size - idx

def modalMatrixQ (modes : Array (Array Int)) (pCos pSin : Array Int)
    (supports : Array (Array (Array (Nat × Int)))) (a0 a1 a2 a3 a4 a5 : Nat) : QTable :=
  let scalars := modalScalars modes pCos pSin a0 a1 a2 a3 a4 a5
  let den : Nat := 10^24
  let diagShift : Int := 10^20
  Array.ofFn (n := 14) fun i =>
    let supI := supports.getD i.val #[]
    Array.ofFn (n := 14) fun j =>
      let s := sumSupportEntries scalars (supI.getD j.val #[]) 0 0
      if i.val == j.val then Q.norm (s - diagShift) den else Q.norm s den

def modalCheckTuple (modes : Array (Array Int)) (pCos pSin : Array Int)
    (supports : Array (Array (Array (Nat × Int)))) (a0 a1 a2 a3 a4 a5 : Nat) : Bool :=
  ldlCheck 14 (modalMatrixQ modes pCos pSin supports a0 a1 a2 a3 a4 a5)

def modalLoop5 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (supports : Array (Array (Array (Nat × Int)))) (a0 a1 a2 a3 a4 a5 : Nat) : Bool :=
  if a5 < 15 then
    if modalCheckTuple modes pCos pSin supports a0 a1 a2 a3 a4 a5 then
      modalLoop5 modes pCos pSin supports a0 a1 a2 a3 a4 (a5 + 1)
    else false
  else true
termination_by 15 - a5

def modalLoop4 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (supports : Array (Array (Array (Nat × Int)))) (a0 a1 a2 a3 a4 : Nat) : Bool :=
  if a4 < 15 then
    if modalLoop5 modes pCos pSin supports a0 a1 a2 a3 a4 a4 then
      modalLoop4 modes pCos pSin supports a0 a1 a2 a3 (a4 + 1)
    else false
  else true
termination_by 15 - a4

def modalLoop3 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (supports : Array (Array (Array (Nat × Int)))) (a0 a1 a2 a3 : Nat) : Bool :=
  if a3 < 15 then
    if modalLoop4 modes pCos pSin supports a0 a1 a2 a3 a3 then
      modalLoop3 modes pCos pSin supports a0 a1 a2 (a3 + 1)
    else false
  else true
termination_by 15 - a3

def modalLoop2 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (supports : Array (Array (Array (Nat × Int)))) (a0 a1 a2 : Nat) : Bool :=
  if a2 < 15 then
    if modalLoop3 modes pCos pSin supports a0 a1 a2 a2 then
      modalLoop2 modes pCos pSin supports a0 a1 (a2 + 1)
    else false
  else true
termination_by 15 - a2

def modalPrefixCheck (modes polys : Array (Array Int)) (a0 a1 : Nat) : Bool :=
  let supports := buildModalSupports modes
  let pCos := Array.ofFn (n := polys.size) fun i => (polys[i]).getD 0 0
  let pSin := Array.ofFn (n := polys.size) fun i => (polys[i]).getD 1 0
  modalLoop2 modes pCos pSin supports a0 a1 a1

/-! ### Engine 4b: Fast lower-triangle bucketed + Bareiss ModalMatrices prefix checker -/

structure SupportBucket where
  p1 : Array Nat
  n1 : Array Nat
  p2 : Array Nat
  n2 : Array Nat
  p4 : Array Nat
  n4 : Array Nat
  other : Array (Nat × Int)

def buildBucketAux (modes : Array (Array Int)) (i j m : Nat) (acc : SupportBucket) :
    SupportBucket :=
  if m < 5670 then
    let row := modes.getD m #[]
    let fi := row.getD (19 + i) 0
    let fj := row.getD (19 + j) 0
    let prod := fi * fj
    let acc' :=
      if prod == 0 then acc
      else if prod == 1 then { acc with p1 := acc.p1.push m }
      else if prod == -1 then { acc with n1 := acc.n1.push m }
      else if prod == 2 then { acc with p2 := acc.p2.push m }
      else if prod == -2 then { acc with n2 := acc.n2.push m }
      else if prod == 4 then { acc with p4 := acc.p4.push m }
      else if prod == -4 then { acc with n4 := acc.n4.push m }
      else { acc with other := acc.other.push (m, prod) }
    buildBucketAux modes i j (m + 1) acc'
  else acc
termination_by 5670 - m

def buildLowerBuckets (modes : Array (Array Int)) : Array (Array SupportBucket) :=
  let empty : SupportBucket := ⟨#[], #[], #[], #[], #[], #[], #[]⟩
  Array.ofFn (n := 14) fun i =>
    Array.ofFn (n := i.val + 1) fun j =>
      buildBucketAux modes i.val j.val 0 empty

def sumAddIdxs (scalars : Array Int) (idxs : Array Nat) (k : Nat) (acc : Int) : Int :=
  if h : k < idxs.size then
    sumAddIdxs scalars idxs (k + 1) (acc + scalars.getD idxs[k] 0)
  else acc
termination_by idxs.size - k

def sumSubIdxs (scalars : Array Int) (idxs : Array Nat) (k : Nat) (acc : Int) : Int :=
  if h : k < idxs.size then
    sumSubIdxs scalars idxs (k + 1) (acc - scalars.getD idxs[k] 0)
  else acc
termination_by idxs.size - k

def sumBucket (scalars : Array Int) (b : SupportBucket) : Int :=
  let s1 := sumSubIdxs scalars b.n1 0 (sumAddIdxs scalars b.p1 0 0)
  let s2 := sumSubIdxs scalars b.n2 0 (sumAddIdxs scalars b.p2 0 0)
  let s4 := sumSubIdxs scalars b.n4 0 (sumAddIdxs scalars b.p4 0 0)
  let sO := sumSupportEntries scalars b.other 0 0
  s1 + 2 * s2 + 4 * s4 + sO

/-- Precompute `(pos4, neg4)` counts for the first 5 angles `(a0..a4)` per mode. -/
def modalCounts5 (modes : Array (Array Int)) (a0 a1 a2 a3 a4 : Nat) : Array Nat × Array Nat :=
  let pos := Array.ofFn (n := 5670) fun m =>
    let row := modes.getD m.val #[]
    (if row.getD (4 + a0) 0 == 1 then 1 else 0) +
    (if row.getD (4 + a1) 0 == 1 then 1 else 0) +
    (if row.getD (4 + a2) 0 == 1 then 1 else 0) +
    (if row.getD (4 + a3) 0 == 1 then 1 else 0) +
    (if row.getD (4 + a4) 0 == 1 then 1 else 0)
  let neg := Array.ofFn (n := 5670) fun m =>
    let row := modes.getD m.val #[]
    (if row.getD (4 + a0) 0 == -1 then 1 else 0) +
    (if row.getD (4 + a1) 0 == -1 then 1 else 0) +
    (if row.getD (4 + a2) 0 == -1 then 1 else 0) +
    (if row.getD (4 + a3) 0 == -1 then 1 else 0) +
    (if row.getD (4 + a4) 0 == -1 then 1 else 0)
  (pos, neg)

def modalScalarsFrom5 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (pos5 neg5 : Array Nat) (a5 : Nat) : Array Int :=
  Array.ofFn (n := 5670) fun m =>
    let row := modes.getD m.val #[]
    let c5 := row.getD (4 + a5) 0
    let pos := pos5.getD m.val 0 + if c5 == 1 then 1 else 0
    let neg := neg5.getD m.val 0 + if c5 == -1 then 1 else 0
    let cl := (row.getD 3 0).toNat
    let idx := 28 * (cl - 1) + pos * (15 - pos) / 2 + neg
    row.getD 0 0 * pCos.getD idx 0 + row.getD 1 0 * pSin.getD idx 0 - row.getD 2 0

def modalLowerIntMat (scalars : Array Int) (buckets : Array (Array SupportBucket)) :
    Array (Array Int) :=
  let diagShift : Int := 10^20
  let empty : SupportBucket := ⟨#[], #[], #[], #[], #[], #[], #[]⟩
  Array.ofFn (n := 14) fun i =>
    let rowB := buckets.getD i.val #[]
    Array.ofFn (n := i.val + 1) fun j =>
      let s := sumBucket scalars (rowB.getD j.val empty)
      if i.val == j.val then s - diagShift else s

def bareissUpdateRow (i j : Nat) (piv prevPiv aik : Int) (colK : Array Int) (rowI : Array Int) :
    Option (Array Int) :=
  if j ≤ i then
    let aij := rowI.getD j 0
    let ajk := colK.getD j 0
    let num := piv * aij - aik * ajk
    if num % prevPiv == 0 then
      bareissUpdateRow i (j + 1) piv prevPiv aik colK (rowI.setIfInBounds j (num / prevPiv))
    else none
  else some rowI
termination_by i + 1 - j

def bareissUpdateRows (n k i : Nat) (piv prevPiv : Int) (colK : Array Int) (A : Array (Array Int)) :
    Option (Array (Array Int)) :=
  if i < n then
    let rowI := A.getD i #[]
    let aik := colK.getD i 0
    match bareissUpdateRow i (k + 1) piv prevPiv aik colK rowI with
    | none => none
    | some rowI' => bareissUpdateRows n k (i + 1) piv prevPiv colK (A.setIfInBounds i rowI')
  else some A
termination_by n - i

def bareissLoop (n k : Nat) (prevPiv : Int) (A : Array (Array Int)) : Option Bool :=
  if k < n then
    let piv := (A.getD k #[]).getD k 0
    if piv ≤ 0 then some false
    else
      let colK := Array.ofFn (n := n) fun r => (A.getD r.val #[]).getD k 0
      match bareissUpdateRows n k (k + 1) piv prevPiv colK A with
      | none => none
      | some A' => bareissLoop n (k + 1) piv A'
  else some true
termination_by n - k

def bareissChecked (n : Nat) (A : Array (Array Int)) : Option Bool :=
  bareissLoop n 0 1 A

def lowerIntMatToQ (n : Nat) (den : Nat) (M : Array (Array Int)) : QTable :=
  Array.ofFn (n := n) fun i =>
    Array.ofFn (n := n) fun j =>
      let v := if j.val ≤ i.val then (M.getD i.val #[]).getD j.val 0
               else (M.getD j.val #[]).getD i.val 0
      Q.norm v den

def modalCheckLowerInt (M : Array (Array Int)) : Bool :=
  match bareissChecked 14 M with
  | some b => b
  | none => ldlCheck 14 (lowerIntMatToQ 14 (10^24) M)

def modalFastLoop5 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (buckets : Array (Array SupportBucket)) (pos5 neg5 : Array Nat) (a5 : Nat) : Bool :=
  if a5 < 15 then
    let scalars := modalScalarsFrom5 modes pCos pSin pos5 neg5 a5
    if modalCheckLowerInt (modalLowerIntMat scalars buckets) then
      modalFastLoop5 modes pCos pSin buckets pos5 neg5 (a5 + 1)
    else false
  else true
termination_by 15 - a5

def modalFastLoop4 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (buckets : Array (Array SupportBucket)) (a0 a1 a2 a3 a4 : Nat) : Bool :=
  if a4 < 15 then
    let (pos5, neg5) := modalCounts5 modes a0 a1 a2 a3 a4
    if modalFastLoop5 modes pCos pSin buckets pos5 neg5 a4 then
      modalFastLoop4 modes pCos pSin buckets a0 a1 a2 a3 (a4 + 1)
    else false
  else true
termination_by 15 - a4

def modalFastLoop3 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (buckets : Array (Array SupportBucket)) (a0 a1 a2 a3 : Nat) : Bool :=
  if a3 < 15 then
    if modalFastLoop4 modes pCos pSin buckets a0 a1 a2 a3 a3 then
      modalFastLoop3 modes pCos pSin buckets a0 a1 a2 (a3 + 1)
    else false
  else true
termination_by 15 - a3

def modalFastLoop2 (modes : Array (Array Int)) (pCos pSin : Array Int)
    (buckets : Array (Array SupportBucket)) (a0 a1 a2 : Nat) : Bool :=
  if a2 < 15 then
    if modalFastLoop3 modes pCos pSin buckets a0 a1 a2 a2 then
      modalFastLoop2 modes pCos pSin buckets a0 a1 (a2 + 1)
    else false
  else true
termination_by 15 - a2

def modalPrefixCheckFast (modes polys : Array (Array Int)) (a0 a1 : Nat) : Bool :=
  let buckets := buildLowerBuckets modes
  let pCos := Array.ofFn (n := polys.size) fun i => (polys[i]).getD 0 0
  let pSin := Array.ofFn (n := polys.size) fun i => (polys[i]).getD 1 0
  modalFastLoop2 modes pCos pSin buckets a0 a1 a1

/-! ### Engine 4c: Two-limb Int64 (base 2^44) zero-allocation path for ModalMatrices -/

def B22Int : Int := 4194304
def B44Int : Int := 17592186044416
def B22I64 : Int64 := 4194304
def B44I64 : Int64 := 17592186044416

def maxUVBound : Int := 4398046511104      -- 2^42
def maxRemBound : Int := 288230376151711744 -- 2^58
def maxPolyBound : Int := 1099511627776    -- 2^40

def intAbsLT (x b : Int) : Bool := decide (-b < x ∧ x < b)

def modesFitI64Aux (modes : Array (Array Int)) (m : Nat) : Bool :=
  if m < 5670 then
    let row := modes.getD m #[]
    if intAbsLT (row.getD 0 0) maxUVBound &&
       intAbsLT (row.getD 1 0) maxUVBound &&
       intAbsLT (row.getD 2 0) maxRemBound then
      modesFitI64Aux modes (m + 1)
    else false
  else true
termination_by 5670 - m

def polysFitI64Aux (pCos pSin : Array Int) (k : Nat) : Bool :=
  if k < pCos.size then
    if intAbsLT (pCos.getD k 0) maxPolyBound &&
       intAbsLT (pSin.getD k 0) maxPolyBound then
      polysFitI64Aux pCos pSin (k + 1)
    else false
  else true
termination_by pCos.size - k

def bucketsNoOtherAux (buckets : Array (Array SupportBucket)) (i j : Nat) : Bool :=
  if i < 14 then
    if j ≤ i then
      let empty : SupportBucket := ⟨#[], #[], #[], #[], #[], #[], #[]⟩
      if ((buckets.getD i #[]).getD j empty).other.isEmpty then
        bucketsNoOtherAux buckets i (j + 1)
      else false
    else bucketsNoOtherAux buckets (i + 1) 0
  else true
termination_by (14 - i, i + 1 - j)

structure UnpackedModes where
  uHi : Array Int64
  uLo : Array Int64
  vHi : Array Int64
  vLo : Array Int64
  rHi : Array Int64
  rLo : Array Int64
  clOff : Array Nat
  codes : Array UInt8   -- 5670 * 15: 1 for +1, 2 for -1, 0 otherwise
  pCosHi : Array Int64
  pCosLo : Array Int64
  pSinHi : Array Int64
  pSinLo : Array Int64

def unpackModes (modes : Array (Array Int)) (pCos pSin : Array Int) : UnpackedModes :=
  let uHi := Array.ofFn (n := 5670) fun m => Int64.ofInt ((modes.getD m.val #[]).getD 0 0 |>.tdiv B22Int)
  let uLo := Array.ofFn (n := 5670) fun m => Int64.ofInt ((modes.getD m.val #[]).getD 0 0 |>.tmod B22Int)
  let vHi := Array.ofFn (n := 5670) fun m => Int64.ofInt ((modes.getD m.val #[]).getD 1 0 |>.tdiv B22Int)
  let vLo := Array.ofFn (n := 5670) fun m => Int64.ofInt ((modes.getD m.val #[]).getD 1 0 |>.tmod B22Int)
  let rHi := Array.ofFn (n := 5670) fun m => Int64.ofInt ((modes.getD m.val #[]).getD 2 0 |>.tdiv B44Int)
  let rLo := Array.ofFn (n := 5670) fun m => Int64.ofInt ((modes.getD m.val #[]).getD 2 0 |>.tmod B44Int)
  let clOff := Array.ofFn (n := 5670) fun m => 28 * (((modes.getD m.val #[]).getD 3 0).toNat - 1)
  let codes := Array.ofFn (n := 5670 * 15) fun k =>
    let m := k.val / 15
    let a := k.val % 15
    let c := (modes.getD m #[]).getD (4 + a) 0
    if c == 1 then (1 : UInt8) else if c == -1 then (2 : UInt8) else (0 : UInt8)
  let pCosHi := Array.ofFn (n := pCos.size) fun k => Int64.ofInt ((pCos[k]).tdiv B22Int)
  let pCosLo := Array.ofFn (n := pCos.size) fun k => Int64.ofInt ((pCos[k]).tmod B22Int)
  let pSinHi := Array.ofFn (n := pSin.size) fun k => Int64.ofInt ((pSin[k]).tdiv B22Int)
  let pSinLo := Array.ofFn (n := pSin.size) fun k => Int64.ofInt ((pSin[k]).tmod B22Int)
  ⟨uHi, uLo, vHi, vLo, rHi, rLo, clOff, codes, pCosHi, pCosLo, pSinHi, pSinLo⟩

def modalCounts5U (u : UnpackedModes) (a0 a1 a2 a3 a4 : Nat) : Array Nat × Array Nat :=
  let pos := Array.ofFn (n := 5670) fun m =>
    let base := m.val * 15
    (if u.codes.getD (base + a0) 0 == 1 then 1 else 0) +
    (if u.codes.getD (base + a1) 0 == 1 then 1 else 0) +
    (if u.codes.getD (base + a2) 0 == 1 then 1 else 0) +
    (if u.codes.getD (base + a3) 0 == 1 then 1 else 0) +
    (if u.codes.getD (base + a4) 0 == 1 then 1 else 0)
  let neg := Array.ofFn (n := 5670) fun m =>
    let base := m.val * 15
    (if u.codes.getD (base + a0) 0 == 2 then 1 else 0) +
    (if u.codes.getD (base + a1) 0 == 2 then 1 else 0) +
    (if u.codes.getD (base + a2) 0 == 2 then 1 else 0) +
    (if u.codes.getD (base + a3) 0 == 2 then 1 else 0) +
    (if u.codes.getD (base + a4) 0 == 2 then 1 else 0)
  (pos, neg)

def modalScalars64Loop (u : UnpackedModes) (pos5 neg5 : Array Nat) (a5 m : Nat)
    (sHi sLo : Array Int64) : Array Int64 × Array Int64 :=
  if m < 5670 then
    let c5 := u.codes.getD (m * 15 + a5) 0
    let pos := pos5.getD m 0 + if c5 == 1 then 1 else 0
    let neg := neg5.getD m 0 + if c5 == 2 then 1 else 0
    let idx := u.clOff.getD m 0 + pos * (15 - pos) / 2 + neg
    let uh := u.uHi.getD m 0
    let ul := u.uLo.getD m 0
    let ch := u.pCosHi.getD idx 0
    let cl := u.pCosLo.getD idx 0
    let mid1 := uh * cl + ul * ch
    let hi1 := uh * ch + mid1 / B22I64
    let lo1 := ul * cl + (mid1 % B22I64) * B22I64
    let vh := u.vHi.getD m 0
    let vl := u.vLo.getD m 0
    let sh := u.pSinHi.getD idx 0
    let sl := u.pSinLo.getD idx 0
    let mid2 := vh * sl + vl * sh
    let hi2 := vh * sh + mid2 / B22I64
    let lo2 := vl * sl + (mid2 % B22I64) * B22I64
    let rawHi := hi1 + hi2 - u.rHi.getD m 0
    let rawLo := lo1 + lo2 - u.rLo.getD m 0
    let finHi := rawHi + rawLo / B44I64
    let finLo := rawLo % B44I64
    modalScalars64Loop u pos5 neg5 a5 (m + 1) (sHi.push finHi) (sLo.push finLo)
  else (sHi, sLo)
termination_by 5670 - m

def sumAdd64 (vals : Array Int64) (idxs : Array Nat) (k : Nat) (acc : Int64) : Int64 :=
  if h : k < idxs.size then
    sumAdd64 vals idxs (k + 1) (acc + vals.getD idxs[k] 0)
  else acc
termination_by idxs.size - k

def sumSub64 (vals : Array Int64) (idxs : Array Nat) (k : Nat) (acc : Int64) : Int64 :=
  if h : k < idxs.size then
    sumSub64 vals idxs (k + 1) (acc - vals.getD idxs[k] 0)
  else acc
termination_by idxs.size - k

def sumBucket64 (sHi sLo : Array Int64) (b : SupportBucket) : Int :=
  let h1 := sumSub64 sHi b.n1 0 (sumAdd64 sHi b.p1 0 0)
  let l1 := sumSub64 sLo b.n1 0 (sumAdd64 sLo b.p1 0 0)
  let h2 := sumSub64 sHi b.n2 0 (sumAdd64 sHi b.p2 0 0)
  let l2 := sumSub64 sLo b.n2 0 (sumAdd64 sLo b.p2 0 0)
  let h4 := sumSub64 sHi b.n4 0 (sumAdd64 sHi b.p4 0 0)
  let l4 := sumSub64 sLo b.n4 0 (sumAdd64 sLo b.p4 0 0)
  (h1.toInt + 2 * h2.toInt + 4 * h4.toInt) * B44Int +
    (l1.toInt + 2 * l2.toInt + 4 * l4.toInt)

def modalLowerIntMat64 (sHi sLo : Array Int64) (buckets : Array (Array SupportBucket)) :
    Array (Array Int) :=
  let diagShift : Int := 10^20
  let empty : SupportBucket := ⟨#[], #[], #[], #[], #[], #[], #[]⟩
  Array.ofFn (n := 14) fun i =>
    let rowB := buckets.getD i.val #[]
    Array.ofFn (n := i.val + 1) fun j =>
      let s := sumBucket64 sHi sLo (rowB.getD j.val empty)
      if i.val == j.val then s - diagShift else s

def modalI64Loop5 (u : UnpackedModes) (buckets : Array (Array SupportBucket))
    (pos5 neg5 : Array Nat) (a5 : Nat) : Bool :=
  if a5 < 15 then
    let (sHi, sLo) := modalScalars64Loop u pos5 neg5 a5 0 (Array.mkEmpty 5670) (Array.mkEmpty 5670)
    if modalCheckLowerInt (modalLowerIntMat64 sHi sLo buckets) then
      modalI64Loop5 u buckets pos5 neg5 (a5 + 1)
    else false
  else true
termination_by 15 - a5

def modalI64Loop4 (u : UnpackedModes) (buckets : Array (Array SupportBucket))
    (a0 a1 a2 a3 a4 : Nat) : Bool :=
  if a4 < 15 then
    let (pos5, neg5) := modalCounts5U u a0 a1 a2 a3 a4
    if modalI64Loop5 u buckets pos5 neg5 a4 then
      modalI64Loop4 u buckets a0 a1 a2 a3 (a4 + 1)
    else false
  else true
termination_by 15 - a4

def modalI64Loop3 (u : UnpackedModes) (buckets : Array (Array SupportBucket))
    (a0 a1 a2 a3 : Nat) : Bool :=
  if a3 < 15 then
    if modalI64Loop4 u buckets a0 a1 a2 a3 a3 then
      modalI64Loop3 u buckets a0 a1 a2 (a3 + 1)
    else false
  else true
termination_by 15 - a3

def modalI64Loop2 (u : UnpackedModes) (buckets : Array (Array SupportBucket))
    (a0 a1 a2 : Nat) : Bool :=
  if a2 < 15 then
    if modalI64Loop3 u buckets a0 a1 a2 a2 then
      modalI64Loop2 u buckets a0 a1 (a2 + 1)
    else false
  else true
termination_by 15 - a2

def modalPrefixCheckI64 (modes polys : Array (Array Int)) (a0 a1 : Nat) : Bool :=
  let buckets := buildLowerBuckets modes
  let pCos := Array.ofFn (n := polys.size) fun i => (polys[i]).getD 0 0
  let pSin := Array.ofFn (n := polys.size) fun i => (polys[i]).getD 1 0
  if modesFitI64Aux modes 0 && polysFitI64Aux pCos pSin 0 && bucketsNoOtherAux buckets 0 0 then
    let u := unpackModes modes pCos pSin
    modalI64Loop2 u buckets a0 a1 a1
  else
    modalFastLoop2 modes pCos pSin buckets a0 a1 a1

end DiskCovering.N23.Lower.NativeKernel
