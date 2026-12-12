module

public import DiskCovering.N13.Lower.Combinatorics.Flags
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

namespace DiskCovering.N13.Lower.Combinatorics.Orbit

structure Representative where
  faces : Nat
  stabilizer : Nat
  kind : Nat
  keyCode : Nat
  deriving DecidableEq, Inhabited

def faceAt (code j : Nat) : Nat := code / 512 ^ j % 512

def faceIds (b code : Nat) : List Nat :=
  (List.range (24-b)).map (faceAt code)

/-- Increasing triples in the exact lexicographic order of the source. -/
def triples : Array (Nat × Nat × Nat) :=
  ((List.range 13).flatMap fun a =>
    ((List.range 13).drop (a+1)).flatMap fun b =>
      ((List.range 13).drop (b+1)).map fun c => (a,b,c)).toArray

def edgeBit (u v : Nat) : Nat := 2 ^ (13 * min u v + max u v)

def boundaryEdges (b : Nat) : Nat :=
  (List.range b).foldl (fun acc u => acc ||| edgeBit u ((u+1)%b)) 0

structure FaceIncidence where
  edges : Nat := 0
  twice : Nat := 0
  tripleEdge : Bool := false
  links : Array (List Nat) := Array.replicate 13 []
  faceMasks : List Nat := []
  deriving Inhabited

def pushLink (links : Array (List Nat)) (v mask : Nat) : Array (List Nat) :=
  links.set! v (mask :: links.getD v [])

def includeFace (acc : FaceIncidence) (fid : Nat) : FaceIncidence :=
  let (a,b,c) := triples.getD fid (0,0,0)
  let edges := edgeBit a b ||| edgeBit a c ||| edgeBit b c
  let va := 2 ^ a
  let vb := 2 ^ b
  let vc := 2 ^ c
  let links := pushLink (pushLink (pushLink acc.links a (vb ||| vc)) b (va ||| vc)) c (va ||| vb)
  { edges := acc.edges ||| edges
    twice := acc.twice ||| (edges &&& acc.edges)
    tripleEdge := acc.tripleEdge || (edges &&& acc.twice != 0)
    links := links
    faceMasks := (va ||| vb ||| vc) :: acc.faceMasks }

def reach (pieces : List Nat) : Nat → Nat → Nat
  | 0, mask => mask
  | fuel+1, mask =>
    let next := pieces.foldl (fun r p => if r &&& p = 0 then r else r ||| p) mask
    if next = mask then mask else reach pieces fuel next

def connected (pieces : List Nat) : Bool :=
  let allVertices := pieces.foldl (fun a p => a ||| p) 0
  !pieces.isEmpty && reach pieces 13 (pieces.headD 0) == allVertices

def countEdges (bits : Nat) : Nat :=
  (List.range 13).foldl (fun acc a => acc +
    (((List.range 13).drop (a+1)).filter fun b => bits &&& edgeBit a b != 0).length) 0

def groupSize (b : Nat) : Nat := 2*b*Nat.factorial (13-b)

/-- Local manifold tests: incidence one on the exact boundary, incidence two
elsewhere, connected links, a connected 1-skeleton and Euler characteristic one. -/
def localTests (b : Nat) (ids : List Nat) : Bool :=
  let incidence := ids.foldl includeFace {}
  !incidence.tripleEdge &&
    (incidence.edges ^^^ incidence.twice == boundaryEdges b) &&
    (13+ids.length == countEdges incidence.edges+1) &&
    (incidence.faceMasks.foldl (fun a p => a ||| p) 0 == 8191) &&
    connected incidence.faceMasks &&
    incidence.links.all connected

def rowFacts (b : Nat) (r : Representative) : Prop :=
  let ids := faceIds b r.faces
  r.faces < 512^(24-b) ∧ ids.Nodup ∧ ids.all (fun fid => fid < 286) = true ∧
    localTests b ids = true ∧ 0 < r.stabilizer ∧
    groupSize b % r.stabilizer = 0 ∧ r.kind < 3 ∧
    Flag.multiplicity b (ids.map (fun id => triples.getD id (0,0,0))) = some (r.keyCode,r.stabilizer)

instance (b : Nat) (r : Representative) : Decidable (rowFacts b r) := by
  unfold rowFacts
  infer_instance

def checkRow (b : Nat) (r : Representative) : Bool := decide (rowFacts b r)

theorem checkRow_sound (b : Nat) (r : Representative) (h : checkRow b r = true) :
    rowFacts b r := by
  unfold checkRow at h
  exact of_decide_eq_true h

def representativeFaces (b : Nat) (r : Representative) : List Flag.Triangle :=
  (faceIds b r.faces).map fun id => triples.getD id (0,0,0)

theorem row_key {b : Nat} {r : Representative} (h : rowFacts b r) :
    Flag.multiplicity b (representativeFaces b r) = some (r.keyCode,r.stabilizer) :=
  h.2.2.2.2.2.2.2

theorem row_stabilizer_bound {b : Nat} {r : Representative} (h : rowFacts b r)
    {A : Type*} [Fintype A] (act : A → (Nat ≃ Nat))
    (automorphism : ∀ a, Flag.Relabel b (representativeFaces b r) (representativeFaces b r) (act a))
    (faithful : ∀ a d, (∀ v, v < 13 → act a v = act d v) → a = d) :
    Fintype.card A ≤ r.stabilizer :=
  Flag.stabilizer_card_le_checked (row_key h) h.2.2.2.2.1 act automorphism faithful

theorem disjoint_of_distinct_keys {b : Nat} {r s : Representative}
    (hr : rowFacts b r) (hs : rowFacts b s) (hne : r.keyCode ≠ s.keyCode) (f : Nat ≃ Nat)
    (d : Flag.Relabel b (representativeFaces b r) (representativeFaces b s) f) : False := by
  have he := d.key
  rw [row_key hr, row_key hs] at he
  exact hne (congrArg Prod.fst (Option.some.inj he)).symm

def Valid (b : Nat) (xs : List Representative) : Prop := ∀ r ∈ xs, rowFacts b r

theorem valid_nil (b : Nat) : Valid b [] := by simp [Valid]

theorem valid_append {b : Nat} {xs ys : List Representative}
    (hx : Valid b xs) (hy : Valid b ys) : Valid b (xs ++ ys) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hx r h
  · exact hy r h

def decodeLoop (pks sts kys : Array Int) : Nat → List Representative → Option (List Representative)
  | 0, acc => some acc
  | i + 1, acc =>
      let pkI := pks[i]!
      let stI := sts[i]!
      let kyI := kys[i]!
      if pkI < 0 || stI < 0 || kyI < 0 then none
      else
        let pk := pkI.toNat
        decodeLoop pks sts kys i (⟨pk / 3, stI.toNat, pk % 3, kyI.toNat⟩ :: acc)

def decodeRows (pksP stsP kysP : Exact.Certificate.CompactStream.Payload) (n : Nat) :
    Option (List Representative) := do
  let pks ← pksP.decode
  let sts ← stsP.decode
  let kys ← kysP.decode
  if pks.size == n && sts.size == n && kys.size == n then
    decodeLoop pks sts kys n []
  else none

def recordedMass (b : Nat) (rows : List Representative) : Nat :=
  (rows.map fun row => groupSize b / row.stabilizer).sum

theorem recordedMass_append (b : Nat) (xs ys : List Representative) :
    recordedMass b (xs ++ ys) = recordedMass b xs + recordedMass b ys := by
  simp only [recordedMass, List.map_append, List.sum_append]

theorem recordedMass_nil (b : Nat) : recordedMass b [] = 0 := rfl

structure BlockCertificate where
  pks : Exact.Certificate.CompactStream.Payload
  sts : Exact.Certificate.CompactStream.Payload
  kys : Exact.Certificate.CompactStream.Payload
  size : Nat
  mass : Nat

def check (b : Nat) (c : BlockCertificate) : Bool :=
  match decodeRows c.pks c.sts c.kys c.size with
  | none => false
  | some rows =>
    rows.all (checkRow b) && decide (rows.length = c.size ∧ recordedMass b rows = c.mass)

theorem check_sound (b : Nat) (c : BlockCertificate) (h : check b c = true) :
    ∃ rows, decodeRows c.pks c.sts c.kys c.size = some rows ∧
      (∀ row ∈ rows, rowFacts b row) ∧ rows.length = c.size ∧ recordedMass b rows = c.mass := by
  cases hd : decodeRows c.pks c.sts c.kys c.size with
  | none => simp [check,hd] at h
  | some rows =>
    have hov : (rows.all (checkRow b) && decide (rows.length = c.size ∧ recordedMass b rows = c.mass)) = true := by
      unfold check at h
      simpa only [hd] using h
    obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp hov
    exact ⟨rows, rfl, fun row hm => checkRow_sound b row (List.all_eq_true.mp ha row hm),
      of_decide_eq_true hn⟩

def checkedRows (c : BlockCertificate) : List Representative :=
  (decodeRows c.pks c.sts c.kys c.size).getD []

theorem checkedRows_spec (b : Nat) (c : BlockCertificate) (h : check b c = true) :
    (∀ row ∈ checkedRows c, rowFacts b row) ∧
      (checkedRows c).length = c.size ∧ recordedMass b (checkedRows c) = c.mass := by
  obtain ⟨rs, hd, ha, hn, hm⟩ := check_sound b c h
  simpa only [checkedRows, hd, Option.getD_some] using And.intro ha (And.intro hn hm)

end DiskCovering.N13.Lower.Combinatorics.Orbit
