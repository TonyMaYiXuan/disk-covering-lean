module

public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N20.Lower.NativeKernel
public import DiskCovering.N20.Lower.Classification.NormalForms.Model
public import DiskCovering.N20.Lower.Classification.NetworkIndex.Catalogue
public import DiskCovering.N20.Lower.Residual.ActualForest
public import DiskCovering.N20.Lower.Residual.CandidateTree

@[expose] public section

/-!
Literal full-network matching.  Canonical keys and binary search are only
lookup accelerators: acceptance checks a complete center/owner/face/slot
bijection using `LiteralTransport.check`.  Its proved soundness transports
all actual anchors, centers, face witnesses and rods, including reflection's
shift of the handoff anchor.  No hash or key equality is used as a geometry
theorem.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.Matching
open Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport

def targets : Array RawRecord := Residual.Forest.ActualForest.rows.push Residual.Forest.CandidateTree.raw

/-- An edge with maximum ordered pair of incident face counts selects a root.
Tied roots all occur in the offline lookup, so the source needs one traversal. -/
def selectEdge (row : RawRecord) : Nat × Bool := Id.run do
  let B := row.boundary
  let mut degree := Array.replicate 20 0
  for (a,b,c) in row.faces do
    for v in [a,b,c] do
      degree := degree.set! v (degree.getD v 0 + 1)
  let mut best := 0
  let mut edge := (0,false)
  for v in List.range B do
    let left := degree.getD ((v+B-1)%B) 0
    let right := degree.getD ((v+1)%B) 0
    let score := 32*degree.getD v 0 + max left right
    if best < score then
      best := score
      edge := (v,decide (right < left))
  return edge

def edgeIndex (a b : Nat) : Nat := 20 * min a b + max a b

def ranksOf (order : Array Nat) : Array Nat := Id.run do
  let mut ranks := Array.replicate 20 20
  for i in List.range order.size do
    let v := order.getD i 20
    if v < 20 then ranks := ranks.set! v i
  return ranks

/-- Walk the face dual from the directed boundary edge. The resulting order
names all twenty sites; every candidate map is independently checked below. -/
def rooted (row : RawRecord) (start : Nat) (back : Bool) : Option (Nat × Array Nat) := do
  let B := row.boundary
  if B < 3 ∨ 20 < B then none else
    let mut order := ((List.range B).map (fun i =>
      if back then (start+B-i)%B else (start+i)%B)).toArray
    let mut next := [(order.getD 0 20,order.getD 1 20)]
    let mut visited := Array.replicate row.faces.size false
    let mut incident : Array (List (Nat × Nat)) := Array.replicate 400 []
    for j in List.range row.faces.size do
      let (a,b,c) := row.faces.getD j (20,20,20)
      for (v,w,t) in [(a,b,c),(a,c,b),(b,c,a)] do
        let e := edgeIndex v w
        incident := incident.set! e ((j,t)::incident.getD e [])
    for _ in List.range (2*row.faces.size+1) do
      match next with
      | [] => break
      | (a,b)::rest =>
        next := rest
        match (incident.getD (edgeIndex a b) []).find? (fun pair => !(visited.getD pair.1 true)) with
        | none => pure ()
        | some (j,c) =>
          visited := visited.set! j true
          if !(order.contains c) then order := order.push c
          next := (a,c)::(c,b)::next
    if order.size != 20 || !(visited.all id) then return ← none
    let ranks := ranksOf order
    let codes := (List.finRange row.faces.size).map fun j =>
      let (a,b,c) := row.faces[j]
      let x := ranks.getD a 20
      let y := ranks.getD b 20
      let z := ranks.getD c 20
      let lo := min x (min y z)
      let hi := max x (max y z)
      400*lo+20*(x+y+z-lo-hi)+hi
    let key := (codes.mergeSort (fun a b => decide (a ≤ b))).foldl (fun acc v => 8000*acc+v) B
    return (key,order)

def keySearch (entries : Array Nat) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, lo, hi => do
    if hi ≤ lo then return ← none
    let mid := (lo+hi)/2
    let value ← entries[mid]?
    let k := value/8388608
    if k=key then return value%8388608
    if k<key then keySearch entries key fuel (mid+1) hi
    else keySearch entries key fuel lo mid

structure Attempt where
  index : Nat
  mapping : Array Nat
  deriving Repr, DecidableEq

def targetBounds : Array Nat := targets.map RawRecord.boundary
def targetFaces : Array (Array (Nat × Nat × Nat)) := targets.map RawRecord.faces

def attemptWithFast (entries : Array Nat) (tBounds : Array Nat)
    (tFaces : Array (Array (Nat × Nat × Nat))) (source : RawRecord) : Option Attempt :=
  match DiskCovering.N20.Lower.NativeKernel.attemptNative entries tBounds tFaces source.boundary source.faces with
  | none => none
  | some (index, perm) => some ⟨index, perm⟩

def attemptWith (entries : Array Nat) (catalogue : Array RawRecord) (source : RawRecord) : Option Attempt :=
  attemptWithFast entries (catalogue.map RawRecord.boundary) (catalogue.map RawRecord.faces) source

def attempt (source : RawRecord) : Option Attempt :=
  attemptWithFast DiskCovering.N20.Lower.Classification.NetworkIndex.entries targetBounds targetFaces source

def tripleKey (x y z : Nat) : Nat :=
  let lo := min x (min y z)
  let hi := max x (max y z)
  400*lo + 20*(x+y+z-lo-hi) + hi

def slotChoice {B F : ℕ} (S T : Network 20 B F) (mapping : Array ℕ)
    (f : Fin F) (g : Fin F) (j : Fin 3) : ℕ :=
  (((List.finRange 3).find? (fun k => decide (
    mapping.getD (S.face f j).val 20 = (T.face g k).val))).map Fin.val).getD 3

def certificate {B F : ℕ} (S T : Network 20 B F) (mapping : Array ℕ) :
    Option (Certificate 20 B F) :=
  let targetCodes := Vector.ofFn fun g : Fin F =>
    tripleKey (T.face g 0).val (T.face g 1).val (T.face g 2).val
  let faceIndices := Vector.ofFn fun f : Fin F =>
    let key := tripleKey (mapping.getD (S.face f 0).val 20)
      (mapping.getD (S.face f 1).val 20) (mapping.getD (S.face f 2).val 20)
    (((List.finRange F).find? (fun g => targetCodes.get g == key)).map Fin.val).getD F
  if hm : mapping.size = 20 ∧
      (∀ i : Fin 20, mapping.getD i.val 20 < 20) ∧
      (∀ i : Fin B, mapping.getD i.val 20 < B) ∧
      (∀ f : Fin F, faceIndices.get f < F) then
    let face := fun f : Fin F => (⟨faceIndices.get f,hm.2.2.2 f⟩ : Fin F)
    let slots := Exact.Certificate.FiniteTable.materialize (fun f j => slotChoice S T mapping f (face f) j)
    if hs : ∀ f : Fin F, ∀ j : Fin 3, slots.get f j < 3 then
      some {
        center := fun i => ⟨mapping.getD i.val 20,hm.2.1 i⟩
        owner := fun i => ⟨mapping.getD i.val 20,hm.2.2.1 i⟩
        face := face
        slot := fun f j => ⟨slots.get f j,hs f j⟩
        reflected := decide (mapping.getD 1 20 ≠ (mapping.getD 0 20+1)%B) }
    else none
  else none

def checkUsing (findMatch : RawRecord → Option Attempt) (catalogue : Array RawRecord)
    (n : ℕ) (source : RawRecord) : Bool :=
  if hs : source.ValidAt n then
    match findMatch source with
    | none => false
    | some a =>
      match catalogue[a.index]? with
      | none => false
      | some target =>
        if ht : target.ValidAt n then
          match certificate (networkAt n source hs) (networkAt n target ht) a.mapping with
          | none => false
          | some c => DiskCovering.N20.Lower.Classification.LiteralTransport.check (networkAt n source hs) (networkAt n target ht) c
        else false
  else false

def check (n : ℕ) (source : RawRecord) : Bool :=
  checkUsing attempt targets n source

def checkWith (entries : Array Nat) (catalogue : Array RawRecord)
    (n : ℕ) (source : RawRecord) : Bool :=
  checkUsing (attemptWith entries catalogue) catalogue n source

def checkWithFast (entries : Array Nat) (tBounds : Array Nat)
    (tFaces : Array (Array (Nat × Nat × Nat))) (catalogue : Array RawRecord)
    (n : ℕ) (source : RawRecord) : Bool :=
  checkUsing (attemptWithFast entries tBounds tFaces) catalogue n source

theorem check_eq_checkWith :
    check = checkWith DiskCovering.N20.Lower.Classification.NetworkIndex.entries targets := rfl

theorem check_eq_checkWithFast :
    check = checkWithFast DiskCovering.N20.Lower.Classification.NetworkIndex.entries targetBounds targetFaces targets := rfl

theorem valid_of_check (n : ℕ) (source : RawRecord) (hc : check n source = true) :
    source.ValidAt n := by
  by_cases hs : source.ValidAt n
  · exact hs
  · simp only [check, checkUsing, dite_eq_right hs, Bool.false_eq_true] at hc

theorem check_sound (n : ℕ) (source : RawRecord) (hs : source.ValidAt n)
    (hc : check n source = true) :
    ∃ (index : ℕ) (target : RawRecord), targets[index]? = some target ∧
      ∃ ht : target.ValidAt n,
        Nonempty (Binding (networkAt n source hs) (networkAt n target ht)) := by
  cases ha : attempt source with
  | none => simp only [check, checkUsing, dite_eq_left hs, ha, Bool.false_eq_true] at hc
  | some a =>
    cases hr : targets[a.index]? with
    | none => simp only [check, checkUsing, dite_eq_left hs, ha, hr, Bool.false_eq_true] at hc
    | some target =>
      by_cases ht : target.ValidAt n
      · cases hd : certificate (networkAt n source hs) (networkAt n target ht) a.mapping with
        | none => simp only [check, checkUsing, dite_eq_left hs, ha, hr, dite_eq_left ht, hd, Bool.false_eq_true] at hc
        | some c =>
          have hv : DiskCovering.N20.Lower.Classification.LiteralTransport.check (networkAt n source hs) (networkAt n target ht) c = true := by
            simpa only [check, checkUsing, dite_eq_left hs, ha, hr, dite_eq_left ht, hd] using hc
          exact ⟨a.index,target,hr,ht,⟨DiskCovering.N20.Lower.Classification.LiteralTransport.sound c hv⟩⟩
      · simp only [check, checkUsing, dite_eq_left hs, ha, hr, dite_eq_right ht, Bool.false_eq_true] at hc

/-- A successful match transports the whole actual realization.  The result
retains all face witnesses and all 114-B rods at the same physical radius. -/
theorem transports (n : ℕ) (source : RawRecord) (hs : source.ValidAt n)
    (hc : check n source = true) {r : ℝ} (x : Realization (networkAt n source hs) r) :
    ∃ (index : ℕ) (target : RawRecord), targets[index]? = some target ∧
      ∃ ht : target.ValidAt n, Nonempty (Realization (networkAt n target ht) r) := by
  obtain ⟨index,target,hrow,ht,⟨binding⟩⟩ := check_sound n source hs hc
  exact ⟨index,target,hrow,ht,⟨binding.transport x⟩⟩

end DiskCovering.N20.Lower.Classification.NormalForms.Matching
