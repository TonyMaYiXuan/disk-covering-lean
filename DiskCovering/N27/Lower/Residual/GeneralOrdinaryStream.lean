module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary
public import DiskCovering.N27.Lower.Residual.TrigReconstruct

@[expose] public section

/-! CompactStream decoder and slice-level certification helpers for general ordinary
and moment residual catalogs. Reconstructs trigonometric bounds deterministically via
`TrigReconstruct` at 10^-20 precision and certifies each block against a slice of
`Sources.rows`, eliminating monolithic catalog-wide `native_decide` passes. -/
namespace DiskCovering.N27.Lower.Residual.GeneralOrdinaryStream
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Exact.Certificate.CompactStream
open DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical DiskCovering.N27.Lower.Residual.OrdinaryEnergy DiskCovering.Exact.Interval DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary

def readFin (n : Nat) : Reader (Fin n) := fun c => do
  let (v, c') ← readNat c
  if h : v < n then some (⟨v, h⟩, c') else none

def readVector {α : Type} (n : Nat) (r : Reader α) : Reader (Fin n → α) := fun c => do
  let (xs, c') ← readMany r n c
  let arr := xs.toArray
  if h : arr.size = n then
    some (fun i => arr[i.val]'(by simpa only [h] using i.isLt), c')
  else none

def readRat : Reader Rat := fun c => do
  let (num, c') ← readInt c
  let (den, c'') ← readNat c'
  if den == 0 then none else some ((num : Rat) / (den : Rat), c'')

def readScaledBounds : Reader Bounds := fun c => do
  let (a, c') ← readInt c
  let (b, c'') ← readInt c'
  some (⟨(a : Rat) / (10^20 : Rat), (b : Rat) / (10^20 : Rat)⟩, c'')

def readTree : Nat → Reader DiskCovering.N27.Lower.Residual.ScalarRemainder.Tree
  | 0, _ => none
  | fuel + 1, c => do
      let (tag, c) ← readNat c
      match tag with
      | 0 => some (.elementary, c)
      | 1 => do
          let (pt, c) ← readRat c
          let (cb, c) ← readScaledBounds c
          let (sb, c) ← readScaledBounds c
          some (.tangent pt cb sb, c)
      | 2 => do
          let (cut, c) ← readRat c
          let (l, c) ← readTree fuel c
          let (r, c) ← readTree fuel c
          some (.split cut l r, c)
      | _ => none

def readScalar : Reader (Option DiskCovering.N27.Lower.Residual.ScalarRemainder.Certificate) := fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 => some (none, c)
  | 1 => do
      let (coef, c) ← readRat c
      let (depth, c) ← readNat c
      let (tree, c) ← readTree depth c
      some (some ⟨coef, tree⟩, c)
  | _ => none

def readSourceData (B : Nat) : Reader Data := fun c => do
  let (centers, c) ← readNat c
  let (faces, c) ← readList (readList readNat) c
  let (weights, c) ← readList readNat c
  let (denom, c) ← readNat c
  let (posNat, c) ← readNat c
  if denom == 0 || posNat > 1 then none
  else some (⟨⟨B, centers, faces⟩, weights, denom, posNat == 1⟩, c)

def decodeSources (B : Nat) (p : Payload) : Option (List Data) :=
  parse p fun c => do
    let (pool, c) ← readArray (readSourceData B) c
    let (indices, c) ← readList (readFin pool.size) c
    some (indices.map (fun i => pool[i.val]'i.isLt), c)

def readPairFin (B : Nat) : Reader (Fin B × Fin B) := fun c => do
  let (a, c) ← readFin B c
  let (b, c) ← readFin B c
  some ((a, b), c)

def readModelStream {B free rods pairs : Nat}
    (h : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate B free rods pairs) :
    Reader (Model B pairs 2) := fun c => do
  let (reference, c) ← readVector pairs readRat c
  let (scalarWitness, c) ← readVector pairs readScalar c
  let freq := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun j => frequency (h.pairs j))
  let consts := Vector.ofFn (fun j => constant (h.pairs j))
  let bounds := Vector.ofFn (fun j => enclosure (h.coefficients j))
  let cosineV := Vector.ofFn (fun j => DiskCovering.N27.Lower.Residual.TrigReconstruct.cosRadBound DiskCovering.N27.Lower.Residual.TrigReconstruct.scale20 (reference j))
  let sineV := Vector.ofFn (fun j => DiskCovering.N27.Lower.Residual.TrigReconstruct.sinRadBound DiskCovering.N27.Lower.Residual.TrigReconstruct.scale20 (reference j))
  let shifts := Vector.ofFn (fun j => shiftBounds (h.pairs j) (reference j))
  let lowers := Vector.ofFn (fun j =>
    price (fun i => pointBounds (freq.get j i)) (lowerTau (h.pairs j)))
  let uppers := Vector.ofFn (fun j =>
    price (fun i => pointBounds (-freq.get j i)) (upperTau (h.pairs j)))
  let initial : Model B pairs 2 := {
    system := system B
    frequency := freq.get
    constant := consts.get
    reference := reference
    weight := h.coefficients
    weightBounds := bounds.get
    cosine := cosineV.get
    sine := sineV.get
    shift := shifts.get
    coefficient := fun _ => 0
    lower := lowers.get
    upper := uppers.get
    scalar := scalarWitness }
  let coefficient := Vector.ofFn (fun j => rounded (10^20)
    (scaleBounds (initial.weightBounds j) (initial.minorant j)).lo)
  some ({ initial with coefficient := coefficient.get }, c)

def readMomentRow (B : Nat) : Reader (DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Row B) := fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 => do let (i, c) ← readFin B c; some (.lower i, c)
  | 1 => do let (i, c) ← readFin B c; some (.upper i, c)
  | 2 => do let (a, c) ← readFin B c; let (b, c) ← readFin B c; some (.product a b, c)
  | 3 => do let (a, c) ← readFin B c; let (b, c) ← readFin B c; some (.leftProduct a b, c)
  | 4 => do let (a, c) ← readFin B c; let (b, c) ← readFin B c; some (.rightProduct a b, c)
  | 5 => do let (a, c) ← readFin B c; let (b, c) ← readFin B c; some (.boxProduct a b, c)
  | 6 => do
      let (q, c) ← readRat c
      let (v, c) ← readVector B readRat c
      some (.square q v, c)
  | _ => none

def readMomentPair (B : Nat) : Reader (Rat × DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Row B) := fun c => do
  let (q, c) ← readRat c
  let (r, c) ← readMomentRow B c
  some ((q, r), c)

def readMoment {B k : Nat} (model : Model B k 2) (target : Rat) :
    Reader (MomentCertificate B 2) := fun c => do
  let (normalizedCap, c) ← readRat c
  let (terms, c) ← readList (readMomentPair B) c
  let (massPrice, c) ← readRat c
  let (fiberPrice, c) ← readVector B readRat c
  let A := quadraticMatrixTable model target
  some ({
    mass := massBounds B
    inverseMass := inverseMass B
    massLower := price (fun _ => pointBounds 1) 1
    massUpper := price (fun _ => pointBounds (-1)) (-1)
    matrix := A.get
    normalizedCap := normalizedCap
    dual := ⟨terms, massPrice, fiberPrice⟩ }, c)

def readEvidence {B k : Nat} (model : Model B k 2) (target : Rat) :
    Reader (Evidence B 2) := fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 => do
      let (tau, c) ← readRat c
      some (.simplex ⟨price model.linearBounds tau⟩, c)
  | 1 => do
      let (rank, c) ← readNat c
      let (epsilon, c) ← readRat c
      let A := quadraticMatrixTable model target
      if rank = 0 then
        some (.homogeneous 0 {
          mass := massBounds B
          inverseMass := inverseMass B
          massLower := price (fun _ => pointBounds 1) 1
          massUpper := price (fun _ => pointBounds (-1)) (-1)
          matrix := A.get
          factor := ⟨fun _ _ => 0, fun _ => 0⟩
          epsilon := epsilon }, c)
      else do
        let (P, c) ← readVector rank (readVector rank readRat) c
        let (groupIndex, c) ← readVector B (readFin rank) c
        let gramState := DiskCovering.Exact.Matrix.RationalLDL.final P
        let fac := DiskCovering.Energy.Graph.GramDomination.cacheCertificate
          ⟨fun k i => gramState.lower (groupIndex i) k, gramState.pivots⟩
        some (.homogeneous rank {
          mass := massBounds B
          inverseMass := inverseMass B
          massLower := price (fun _ => pointBounds 1) 1
          massUpper := price (fun _ => pointBounds (-1)) (-1)
          matrix := A.get
          factor := fac
          epsilon := epsilon }, c)
  | 2 => do
      let (m, c) ← readMoment model target c
      some (.moment m, c)
  | _ => none

/-- Decode a single `Entry B` bound directly to source data `d`. -/
def readEntryForData (B : Nat) (d : Data) (target : Rat) : Reader (Entry B) := fun c =>
  let free := d.geometry.N + d.geometry.faces.length
  let raw := ((List.finRange d.geometry.rods.length).filter
    (fun r => decide (0 < d.weightNat r))).toArray
  let e := raw.size
  let rawRod : Fin e → d.Rod := fun i => raw[i.val]'i.isLt
  let table := DiskCovering.N27.Lower.Residual.OrdinaryRodTable.materialize d.geometry
  let edgesListOpt := (List.finRange e).mapM (fun i => do
    let endpoints := DiskCovering.N27.Lower.Residual.OrdinaryRodTable.ends table (rawRod i)
    let va := label B d.geometry.N endpoints.1
    let vb := label B d.geometry.N endpoints.2
    let a ← if ha : va < B + free then some ⟨va, ha⟩ else none
    let b ← if hb : vb < B + free then some ⟨vb, hb⟩ else none
    some (a, b))
  match edgesListOpt with
  | none => none
  | some edgesList =>
      let edgesArray := edgesList.toArray
      if he : edgesArray.size = e then
        let edges : Fin e → Fin (B + free) × Fin (B + free) :=
          fun i => edgesArray[i.val]'(by simpa only [he] using i.isLt)
        let weightsV := Vector.ofFn (fun i : Fin e =>
          (d.weightNat (rawRod i) : Rat) / (d.denominator : Rat))
        match readNat c with
        | none => none
        | some (k, c1) =>
            match readVector k (readPairFin B) c1 with
            | none => none
            | some (pairs, c2) =>
                let harmonic := DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.propose edges weightsV.get pairs
                  (DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder d.geometry.N free)
                match readModelStream harmonic c2 with
                | none => none
                | some (model, c3) =>
                    match readEvidence model target c3 with
                    | none => none
                    | some (evidence, c4) =>
                        some (⟨free, e, k, ⟨d, harmonic, rawRod,
                          Fin.addCases (fun i => .inl (.anchor i.val))
                            (fun i => if i.val < d.geometry.N then .inr i.val
                              else .inl (.face (i.val - d.geometry.N))),
                          model, evidence⟩⟩, c4)
      else none

theorem readEntryForData_data (B : Nat) (d : Data) (target : Rat) (c : Cursor)
    (entry : Entry B) (c' : Cursor)
    (h : readEntryForData B d target c = some (entry, c')) :
    entry.certificate.data = d := by
  dsimp only [readEntryForData] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  injection h with hpair
  cases hpair
  rfl

def readSliceEntries (B : Nat) (target : Rat) : List Data → Reader (List (Entry B))
  | [], c => some ([], c)
  | d :: ds, c => do
      let (e, c1) ← readEntryForData B d target c
      let (es, c2) ← readSliceEntries B target ds c1
      some (e :: es, c2)

theorem readSliceEntries_map_data (B : Nat) (target : Rat) (ds : List Data) (c : Cursor)
    (rows : List (Entry B)) (c' : Cursor)
    (h : readSliceEntries B target ds c = some (rows, c')) :
    rows.map (fun e => e.certificate.data) = ds := by
  induction ds generalizing c rows with
  | nil =>
      simp only [readSliceEntries] at h
      cases h
      rfl
  | cons d ds ih =>
      unfold readSliceEntries at h
      cases he : readEntryForData B d target c with
      | none => simp [he] at h
      | some p1 =>
          rcases p1 with ⟨e, c1⟩
          simp only [he, bind, Option.bind] at h
          cases hes : readSliceEntries B target ds c1 with
          | none => simp [hes] at h
          | some p2 =>
              rcases p2 with ⟨es, c2⟩
              simp only [hes] at h
              cases h
              simp only [List.map_cons, readEntryForData_data B d target c e c1 he, ih c1 es hes]

def decodeSlice (B : Nat) (slice : List Data) (target : Rat) (p : Payload) :
    Option (List (Entry B)) :=
  parse p (readSliceEntries B target slice)

theorem decodeSlice_map_data (B : Nat) (slice : List Data) (target : Rat) (p : Payload)
    (rows : List (Entry B)) (h : decodeSlice B slice target p = some rows) :
    rows.map (fun e => e.certificate.data) = slice := by
  unfold decodeSlice parse at h
  cases hd : p.decode with
  | none => simp [hd] at h
  | some data =>
      simp only [hd, bind, Option.bind] at h
      cases hr : readSliceEntries B target slice ⟨data, 0⟩ with
      | none => simp [hr] at h
      | some res =>
          rcases res with ⟨rs, cur⟩
          simp only [hr] at h
          split at h
          · injection h with hrs
            subst hrs
            exact readSliceEntries_map_data B target slice ⟨data, 0⟩ rs cur hr
          · contradiction

def accepts (B : Nat) (slice : List Data) (target : Rat) (p : Payload) : Bool :=
  match decodeSlice B slice target p with
  | none => false
  | some rows => rows.all (fun entry => entry.check target)

def sliceRange (xs : List Data) (start stop : Nat) : List Data :=
  (xs.drop start).take (stop - start)

theorem sliceRange_append (xs : List Data) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    sliceRange xs a b ++ sliceRange xs b c = sliceRange xs a c := by
  unfold sliceRange
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  have hc : c - a = (b - a) + (c - b) := by omega
  have hdrop : xs.drop b = (xs.drop a).drop (b - a) := by
    conv_lhs => rw [hb, ← List.drop_drop]
  rw [hdrop, hc, List.take_add]

theorem sliceRange_zero_eq (xs : List Data) {N : Nat} (h : xs.length = N) :
    sliceRange xs 0 N = xs := by
  unfold sliceRange
  rw [List.drop_zero, Nat.sub_zero, ← h, List.take_length]

structure CheckedRange (B : Nat) (allData : List Data) (target : Rat) (start stop : Nat) where
  hle : start ≤ stop
  block : {rows : List (Entry B) // rows.all (fun entry => entry.check target) = true}
  datas : block.val.map (fun entry => entry.certificate.data) = sliceRange allData start stop

def checkedRangeOfManual (B : Nat) (allData : List Data) (target : Rat) (start stop : Nat)
    (hle : start ≤ stop) (p : Payload)
    (hdec : (decodeSlice B (sliceRange allData start stop) target p).isSome = true)
    (hchk : ((decodeSlice B (sliceRange allData start stop) target p).getD []).all
      (fun entry => entry.check target) = true) :
    CheckedRange B allData target start stop := by
  have hdatas : ((decodeSlice B (sliceRange allData start stop) target p).getD []).map
      (fun entry => entry.certificate.data) = sliceRange allData start stop := by
    cases hd : decodeSlice B (sliceRange allData start stop) target p with
    | none => simp [hd] at hdec
    | some rows => exact decodeSlice_map_data B (sliceRange allData start stop) target p rows hd
  exact ⟨hle, ⟨(decodeSlice B (sliceRange allData start stop) target p).getD [], hchk⟩, hdatas⟩

def checkedRangeOfAccepts (B : Nat) (allData : List Data) (target : Rat) (start stop : Nat)
    (hle : start ≤ stop) (p : Payload)
    (hacc : accepts B (sliceRange allData start stop) target p = true) :
    CheckedRange B allData target start stop := by
  have hdec : (decodeSlice B (sliceRange allData start stop) target p).isSome = true := by
    unfold accepts at hacc
    cases hd : decodeSlice B (sliceRange allData start stop) target p <;> simp [hd] at hacc ⊢
  have hchk : ((decodeSlice B (sliceRange allData start stop) target p).getD []).all
      (fun entry => entry.check target) = true := by
    unfold accepts at hacc
    cases hd : decodeSlice B (sliceRange allData start stop) target p with
    | none => simp [hd] at hacc
    | some rows => simpa [hd] using hacc
  exact checkedRangeOfManual B allData target start stop hle p hdec hchk

inductive CheckedChain (B : Nat) (allData : List Data) (target : Rat) : Nat → Nat → Type where
  | empty (s : Nat) : CheckedChain B allData target s s
  | cons {a b c : Nat} (head : CheckedRange B allData target a b)
      (tail : CheckedChain B allData target b c) : CheckedChain B allData target a c

theorem CheckedChain.hle {B : Nat} {allData : List Data} {target : Rat} {a b : Nat} :
    CheckedChain B allData target a b → a ≤ b
  | .empty _ => Nat.le_refl _
  | .cons h t => Nat.le_trans h.hle t.hle

def CheckedChain.blocks {B : Nat} {allData : List Data} {target : Rat} {a b : Nat} :
    CheckedChain B allData target a b →
    List {rows : List (Entry B) // rows.all (fun entry => entry.check target) = true}
  | .empty _ => []
  | .cons h t => h.block :: t.blocks

theorem CheckedChain.map_data {B : Nat} {allData : List Data} {target : Rat} {a b : Nat}
    (ch : CheckedChain B allData target a b) :
    ((ch.blocks.map Subtype.val).flatten).map (fun entry => entry.certificate.data) =
      sliceRange allData a b := by
  induction ch with
  | empty s =>
      simp only [blocks, List.map_nil, List.flatten_nil, sliceRange, Nat.sub_self, List.take_zero]
  | cons head tail ih =>
      simp only [blocks, List.map_cons, List.flatten_cons, List.map_append]
      rw [head.datas, ih]
      exact sliceRange_append allData head.hle tail.hle

end DiskCovering.N27.Lower.Residual.GeneralOrdinaryStream
