module

public import DiskCovering.N16.Lower.Classification.FanTargets

@[expose] public section

/-! Direct finite witnesses for the positive-fan parameter domain.  This is
    deliberately separate from the geometry that must produce those parameters. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16

structure FanKey where
  boundary : ℕ
  earMask : ℕ
  fan : List ℕ
  deriving DecidableEq, Repr

structure FanEdge where
  source : ℕ
  target : ℕ
  weight : ℤ
  /-- 0 = upper boundary arc, 1 = lower boundary arc, 2 = rod path. -/
  kind : ℕ
  cap : ℕ
  path : List ℕ
  deriving DecidableEq, Repr

structure FanMap where
  caseIndex : ℕ
  site : List ℕ
  face : List ℕ
  rotation : ℕ
  reverse : Bool
  deriving DecidableEq, Repr

inductive FanWitness where
  | negative (cycle : List FanEdge)
  | model (map : FanMap)
  deriving DecidableEq, Repr

structure FanRow where
  key : FanKey
  witness : FanWitness
  deriving DecidableEq, Repr

def fanVectors : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n+1, lo, hi =>
      (List.range (hi-lo+1)).flatMap fun j =>
        (fanVectors n lo hi).map fun tail => (lo+j)::tail

def fanEarMask (fan : List ℕ) (guard : ℕ) (after : Bool) : ℕ :=
  let p := (fan.take (guard+1)).sum % 11
  let ear := if after then p+1 else if p == 0 then 11 else p
  2^ear

/-- The semantic 35 + 19 + 128 parameter domain, without graph search. -/
def fanDomain : List FanKey :=
  let b11 := (fanVectors 5 1 3).filter fun fan =>
    fan.sum == 11 && decide (fan.count 1 ≤ 1)
  let b12zero := (fanVectors 4 2 4).filter fun fan => fan.sum == 12
  let b12one := (fanVectors 4 2 4).filter fun fan => fan.sum == 11
  (b11.map fun fan => ⟨11, 0, fan⟩) ++
  (b12zero.map fun fan => ⟨12, 0, fan⟩) ++
  (b12one.flatMap fun fan => (List.range 4).flatMap fun guard =>
    [⟨12, fanEarMask fan guard false, fan⟩, ⟨12, fanEarMask fan guard true, fan⟩])

def fanGet (xs : List ℕ) (i : ℕ) : ℕ := (xs[i]?).getD 0

/-- The four explicit face families in the positive-fan construction. -/
def fanFaces (key : FanKey) : List Face :=
  let B := key.boundary
  let I := 16-B
  let outer := (List.range B).filter fun v => (key.earMask / 2^v) % 2 == 0
  let b := outer.length
  let outerAt := fun i => fanGet outer (i % b)
  let core := (List.range (I-2)).map fun j => (B, B+j+1, B+j+2)
  let ears := ((List.range B).filter fun v => (key.earMask / 2^v) % 2 == 1).map
    fun v => ((v+B-1)%B, v, (v+1)%B)
  let mixed := (List.range I).flatMap fun j =>
    let start := (key.fan.take j).sum
    let count := fanGet key.fan j
    ((List.range count).map fun h => (outerAt (start+h), outerAt (start+h+1), B+j)) ++
      [(outerAt (start+count), B+j, B+((j+1)%I))]
  core ++ ears ++ mixed

def fanPermCheck (n : ℕ) (p : List ℕ) : Bool :=
  p.length == n && (List.range n).all fun j => p.count j == 1

def fanSameFace (p : List ℕ) (f g : Face) : Bool :=
  let src := (Face.sites f).map (fanGet p)
  let dst := Face.sites g
  (List.range 16).all fun j => src.count j == dst.count j

/-- A face permutation and a dihedral boundary permutation are checked
    against the existing original Fin-176 face table, including case 163. -/
def fanMapCheck (key : FanKey) (m : FanMap) : Bool :=
  if m.caseIndex < 176 then
    let target := fanTargetFaces m.caseIndex
    let source := fanFaces key
    let B := key.boundary
    decide (m.caseIndex ∈ fanTargetIds) &&
    decide (B = if m.caseIndex < 93 then 11 else 12) &&
    decide (m.rotation < B) &&
    fanPermCheck 16 m.site && fanPermCheck source.length m.face &&
    decide (source.length = target.length) &&
    (List.range B).all (fun v =>
      fanGet m.site v ==
        (if m.reverse then (m.rotation+B-v) % B else (m.rotation+v) % B)) &&
    (List.range source.length).all (fun i =>
      let f := (source[i]?).getD (0,0,0)
      let g := (target[fanGet m.face i]?).getD (0,0,0)
      fanSameFace m.site f g)
  else false

def fanRodEdge (B : ℕ) (faces : List Face) (u v : ℕ) : Bool :=
  let a := min u v
  let b := max u v
  (decide (a < B ∧ B ≤ b ∧ b < B+16) &&
    (b-B == a || b-B == (a+1)%B)) ||
  (decide (B ≤ a ∧ a < B+16 ∧ B+16 ≤ b ∧ b < B+16+faces.length) &&
    (Face.sites ((faces[b-(B+16)]?).getD (0,0,0))).contains (a-B))

def fanEdgeCheck (B : ℕ) (faces : List Face) (e : FanEdge) : Bool :=
  decide (e.source < B ∧ e.target < B) &&
  if e.kind == 0 then
    decide (e.target = (e.source+1)%B) &&
      decide (e.weight = 9974 - if e.target == 0 then 100000 else 0)
  else if e.kind == 1 then
    decide (e.source = (e.target+1)%B) &&
      decide (e.weight = if e.source == 0 then 100000 else 0)
  else if e.kind == 2 then
    (e.cap == 21143 || e.cap == 37566) && decide (e.source ≠ e.target) &&
    decide (2 ≤ e.path.length ∧ e.path.length-1 ≤ if e.cap == 21143 then 4 else 6) &&
    decide (e.path.head? = some e.source ∧ e.path.getLast? = some e.target) &&
    e.path.all (fun v => decide (v < 46)) &&
    (List.range (e.path.length-1)).all (fun i =>
      fanRodEdge B faces (fanGet e.path i) (fanGet e.path (i+1))) &&
    decide (((e.target+B-e.source)%B)*9974 < 100000-e.cap) &&
    decide (e.weight = (e.cap : ℤ) - if e.target < e.source then 100000 else 0)
  else false

/-- Follow a proposed directed walk, rejecting a break in adjacency. -/
def fanWalkEnd : ℕ → List FanEdge → Option ℕ
  | current, [] => some current
  | current, e::rest =>
      if e.source == current then fanWalkEnd e.target rest else none

def fanFirst (cycle : List FanEdge) : FanEdge :=
  cycle.head?.getD ⟨0,0,0,0,0,[]⟩

def fanCycleCheck (key : FanKey) (cycle : List FanEdge) : Bool :=
  decide (0 < cycle.length ∧ cycle.length ≤ key.boundary) &&
  cycle.all (fanEdgeCheck key.boundary (fanFaces key)) &&
  decide (fanWalkEnd (fanFirst cycle).source cycle = some (fanFirst cycle).source) &&
  decide ((cycle.map FanEdge.weight).sum < 0)

def fanRowCheck (row : FanRow) : Bool :=
  match row.witness with
  | .negative cycle => fanCycleCheck row.key cycle
  | .model map => fanMapCheck row.key map

def fanCertificateCheck (rows : List FanRow) : Bool :=
  decide (fanDomain.length = 182 ∧ rows.length = 182 ∧ fanDomain.Nodup) &&
  rows.all fanRowCheck &&
  fanDomain.all (fun key => (rows.map FanRow.key).count key == 1)

end DiskCovering.N16.Classification
