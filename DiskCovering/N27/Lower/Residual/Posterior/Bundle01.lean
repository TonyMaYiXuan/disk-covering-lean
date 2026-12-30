module

public import DiskCovering.N27.Lower.Residual.Posterior.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesKernel

@[expose] public section

section
namespace DiskCovering.N27.Lower.Residual.Posterior.EndpointBlock

open DiskCovering.N27.Lower.Residual.PhaseClosure DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure.CompactSourcesKernel DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesKernel

def entry (n : Nat) : Parser (Nat × Packed n) := do
  let key ← nat
  let source ← DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel.data
  let auxiliary ← DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel.data
  let bound ← nat
  let st ← get
  if st.position + bound ≤ st.words.size then
    let some p := parseWords (recordUsing true n source auxiliary)
      (st.words.extract st.position (st.position+bound)) | reject
    set {st with position := st.position+bound}
    return (key,p)
  else reject

def parser (n : Nat) : Parser (List (Nat × Packed n)) := do
  let version ← nat
  let owner ← nat
  let count ← nat
  if version = 1 ∧ owner = n+1 ∧ 5 ≤ count ∧ count ≤ 30 then fixedList count (entry n)
  else reject

def decode (n : Nat) (code : String) : Option (List (Nat × Packed n)) := do
  parseWords (parser n) (← dictionaryWords code)

def accepts {n : Nat} (family : Family n) (keys : List Nat) (code : String) : Bool :=
  match decode n code with
  | none => false
  | some rows => decide (rows.map Prod.fst = keys) && DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesKernel.check family rows

abbrev Block {n : Nat} (family : Family n) := {keys : List Nat //
  ∀ i : Fin family.count, i.val ∈ keys → DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n (family.source i) (family.auxiliary i)}

def checked {n : Nat} (hn : 0 < n) (family : Family n) (keys : List Nat) (code : String)
    (h : accepts family keys code = true) : Block family := by
  refine ⟨keys, ?_⟩
  intro i hi
  cases hp : decode n code with
  | none => simp [accepts,hp] at h
  | some rows =>
    rw [accepts,hp] at h
    obtain ⟨he,ok⟩ := Bool.and_eq_true_iff.mp h
    have hk : rows.map Prod.fst = keys := of_decide_eq_true he
    rw [← hk] at hi
    intro R C hcount frame hframe source paths same
    exact complete_key family rows (checked_member hn family rows ok) i hi C hcount frame hframe source paths same

def join {n : Nat} {f : Family n} (bs : List (Block f)) : Block f :=
  ⟨bs.flatMap Subtype.val, by
    intro i hi
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hi
    exact b.property i h⟩

end DiskCovering.N27.Lower.Residual.Posterior.EndpointBlock
end

section
/-! CompactStream decoder and TrigReconstruct/SegmentBounds verifier for
`Posterior` endpoint certificates (`B16.First`, `B16.Second`, `B17.Prefix`).

Reuses `CompactSourcesKernel` family source/auxiliary data, reconstructs
`cosine`/`sine` bounds via `TrigReconstruct.{cosRadBound, sinRadBound}`,
reconstructs `shift` via `ElementaryPhaseBatch.Pair.segmentBounds`, and
derives the homogeneous matrix from the polynomial via `homogeneousMatrix`. -/
namespace DiskCovering.N27.Lower.Residual.Posterior.EndpointStream

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.Exact.Certificate
open DiskCovering.Exact.Certificate.CompactStream

open DiskCovering.N27.Lower.Residual.PhaseClosure DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactOrdinaryKernel
open DiskCovering.N27.Lower.Residual.Posterior.PhaseClosure.CompactSourcesKernel DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesKernel

def readRefRat : Reader Rat := fun c => do
  let (tag, c1) ← readNat c
  match tag with
  | 0 =>
      let (m, c2) ← readInt c1
      some ((m : Rat) / 1000000000000000000, c2)
  | 1 => DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c1
  | _ => none

def readAffine (b : Nat) : Reader (DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Affine b) := fun c => do
  let (k, c1) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c
  let (v, c2) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readVector b DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c1
  some (⟨k, v⟩, c2)

def readSparsePrice (rows : Nat) : Reader (Fin rows → Rat) := fun c => do
  let (values, c1) ← readList (DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readPair (DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readFin rows) DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat) c
  if (values.map (fun p => p.1.val)).Nodup then
    let table := values.foldl (fun a p => a.set! p.1.val p.2) (Array.replicate rows (0 : Rat))
    some (fun i => table[i.val]?.getD 0, c1)
  else none

def readPairWitness {n : Nat} (cap : Rat) (left right : Fin (n + 1)) (weight : Rat) :
    Reader (DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair (n + 1)) := fun c => do
  let (reference, c1) ← readRefRat c
  let (minorant, c2) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c1
  let cosine := DiskCovering.N27.Lower.Residual.TrigReconstruct.cosRadBound DiskCovering.N27.Lower.Residual.TrigReconstruct.scale18 reference
  let sine := DiskCovering.N27.Lower.Residual.TrigReconstruct.sinRadBound DiskCovering.N27.Lower.Residual.TrigReconstruct.scale18 reference
  let basePair : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Pair (n + 1) :=
    ⟨left, right, weight, reference, ⟨0, 0⟩, cosine, sine⟩
  let seg := basePair.segmentBounds cap
  let shift : DiskCovering.Exact.Interval.Bounds :=
    ⟨min 0 (seg.1 - reference), max 0 (seg.2 - reference)⟩
  some (⟨{ basePair with shift := shift }, minorant⟩, c2)

def readPairsIndexed {n : Nat} {source : Data} (net : Network n source) (cap : Rat) :
    Reader (Fin net.pairs → DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair (n + 1)) := fun c =>
  let rec go (idx : Nat) (acc : Array (DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair (n + 1))) (cur : Cursor) :
      Option (Array (DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Pair (n + 1)) × Cursor) :=
    if h : idx < net.pairs then
      let ab := net.harmonic.pairs ⟨idx, h⟩
      let w := net.harmonic.coefficients ⟨idx, h⟩
      do
        let (pw, cur') ← readPairWitness cap ab.1 ab.2 w cur
        go (idx + 1) (acc.push pw) cur'
    else
      some (acc, cur)
  termination_by net.pairs - idx
  do
    let (arr, c') ← go 0 (Array.emptyWithCapacity net.pairs) c
    if ht : arr.size = net.pairs then
      some (fun i => arr[i.val]'(by rw [ht]; exact i.isLt), c')
    else none

def readBound (b p : Nat) (auxiliary : Data) (width : RodCount auxiliary) :
    Reader (DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch.Bound b auxiliary p) := fun c => do
  let (index, c1) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readFin p c
  let (left, c2) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readFin b c1
  let (right, c3) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readFin b c2
  let (count, c4) ← readNat c3
  let (edges, c5) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readFin 4 c4
  let (route, c6) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readPathWithCount auxiliary width c5
  let (mass, c7) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c6
  some (⟨index, ⟨left, right, count, edges, route⟩, mass⟩, c7)

def readMoment (b p : Nat) (matrix : Fin b → Fin b → Rat) (cap : Rat) :
    Reader (Sigma (fun r => DiskCovering.N27.Lower.Residual.MomentPhaseBatch.Certificate b p r)) := fun c => do
  let (pathRows, c1) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readVector p (readAffine b) c
  let (squares, c2) ← readList (readAffine b) c1
  let rows := momentRows b p squares
  let (prices, c3) ← readSparsePrice rows.size c2
  let (equalities, c4) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readVector (b + 1) DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c3
  some (⟨rows.size, ⟨matrix, cap, pathRows, fun i => rows[i.val]'i.isLt, prices, equalities⟩⟩, c4)

def readRecord (n : Nat) (source auxiliary : Data) : Reader (Packed n) := fun c => do
  if source.geometry.B ≠ n + 1 ∨ auxiliary.geometry.B ≠ n + 1 then none else do
    let (net, c1) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readNetwork n source c
    let (seventh, c2) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readBool c1
    let (cap, c3) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c2
    let (normalizedCap, c4) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c3
    let (pairs, c5) ← readPairsIndexed net cap c4
    let (lower, c6) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readVector (n + 1) DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c5
    let (upper, c7) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readVector (n + 1) DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c6
    let elementary : DiskCovering.N27.Lower.Residual.SeventhPhaseBatch.Certificate (n + 1) net.pairs := ⟨cap, pairs, lower, upper⟩
    let ordinary : DiskCovering.N27.Lower.Residual.ElementaryPhaseBatch.Certificate (n + 1) net.pairs :=
      ⟨cap, fun i => (pairs i).base, lower, upper⟩
    let mass := DiskCovering.N27.Lower.Residual.DeficitPhaseBatch.budgetBounds (n + 1) cap
    let table := if seventh then
      DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.seventhHomogeneousMatrix elementary
        (DiskCovering.N27.Root.upperRadiusQ^2) mass
    else
      DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.elementaryHomogeneousMatrix ordinary
        (DiskCovering.N27.Root.upperRadiusQ^2) mass
    let matrix := table.get
    let (kind, c8) ← readNat c7
    match kind with
    | 0 =>
        let (epsilon, c9) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readRat c8
        let (strategy, c10) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readFin 2 c9
        let (labels, c11) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readVector (n + 1) readNat c10
        let positive := fun i j : Fin (n + 1) =>
          if strategy.val = 0 then
            if labels i = labels j then matrix i j - (if i = j then epsilon else 0) else 0
          else if i = j then matrix i j - epsilon else min (matrix i j) 0
        let gram := DiskCovering.N27.Lower.Residual.Posterior.NativeBridge.proposeGramIdNative positive
        if seventh then
          let physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs (n + 1) := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := positive, gram := gram, epsilon := epsilon }
          some (.gram physical auxiliary, c11)
        else
          let physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs (n + 1) := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := positive, gram := gram, epsilon := epsilon }
          some (.elementaryGram physical auxiliary, c11)
    | 1 =>
        let (⟨_, moment⟩, c9) ← readMoment (n + 1) 0 matrix normalizedCap c8
        if seventh then
          let physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0, Fin.elim0⟩, epsilon := 0 }
          some (.moment physical moment auxiliary, c9)
        else
          let physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0, Fin.elim0⟩, epsilon := 0 }
          some (.elementaryMoment physical moment auxiliary, c9)
    | 2 =>
        let (paths, c9) ← readNat c8
        let (⟨_, moment⟩, c10) ← readMoment (n + 1) paths matrix normalizedCap c9
        let (active, c11) ← readNat c10
        let auxWidth := rodCount auxiliary
        let (bounds, c12) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readVector active (readBound (n + 1) paths auxiliary auxWidth) c11
        if seventh then
          let physical : DiskCovering.N27.Lower.Residual.SeventhEnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := elementary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0, Fin.elim0⟩, epsilon := 0 }
          some (.routed ⟨physical, moment, auxiliary, bounds⟩, c12)
        else
          let physical : DiskCovering.N27.Lower.Residual.EnergyPhysicalPhaseBatch.Certificate n net.free net.rods net.pairs 0 := {
            data := source, harmonic := net.harmonic, rawRod := net.rawRod,
            vertex := fun i => DiskCovering.N27.Lower.Residual.CompactPath.vertex source i.val,
            elementary := ordinary, normalizedCap := normalizedCap,
            matrix := matrix, positive := fun _ _ => 0,
            gram := ⟨Fin.elim0, Fin.elim0⟩, epsilon := 0 }
          some (.elementaryRouted ⟨physical, moment, auxiliary, bounds⟩, c12)
    | _ => none

def readEntry {n : Nat} (family : Family n) : Reader (Nat × Packed n) := fun c => do
  let (key, c1) ← DiskCovering.N27.Lower.Residual.Posterior.OrdinaryStream.readFin family.count c
  let (rec, c2) ← readRecord n (family.source key) (family.auxiliary key) c1
  some ((key.val, rec), c2)

def readBlock {n : Nat} (family : Family n) (payload : Payload) : Option (List (Nat × Packed n)) :=
  parse payload fun c => do
    let (version, c1) ← readNat c
    let (owner, c2) ← readNat c1
    let (count, c3) ← readNat c2
    if version = 1 ∧ owner = n + 1 ∧ 1 ≤ count then
      readMany (readEntry family) count c3
    else none

def accepts {n : Nat} (family : Family n) (keys : List Nat) (payload : Payload) : Bool :=
  match readBlock family payload with
  | none => false
  | some rows => decide (rows.map Prod.fst = keys) && DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesKernel.check family rows

def checked {n : Nat} (hn : 0 < n) (family : Family n) (keys : List Nat) (payload : Payload)
    (h : accepts family keys payload = true) : DiskCovering.N27.Lower.Residual.Posterior.EndpointBlock.Block family := by
  refine ⟨keys, ?_⟩
  intro i hi
  cases hp : readBlock family payload with
  | none => simp [accepts, hp] at h
  | some rows =>
    rw [accepts, hp] at h
    obtain ⟨he, ok⟩ := Bool.and_eq_true_iff.mp h
    have hk : rows.map Prod.fst = keys := of_decide_eq_true he
    rw [← hk] at hi
    intro R C hcount frame hframe source paths same
    exact complete_key family rows (checked_member hn family rows ok) i hi C hcount frame hframe source paths same

end DiskCovering.N27.Lower.Residual.Posterior.EndpointStream
end
