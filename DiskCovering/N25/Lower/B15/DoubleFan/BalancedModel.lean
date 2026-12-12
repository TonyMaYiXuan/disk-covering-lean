module

public import DiskCovering.N25.Lower.B15.DoubleFan.Actual
meta import DiskCovering.N25.Lower.B15.DoubleFan.Actual

@[expose] public section

/-! The balanced annulus has one single outer step at shell 3. It fixes the
reflection on shell sites, owners and switches. Deep labels may be exchanged. -/

namespace DiskCovering.N25.Lower.B15.DoubleFan.Balanced

abbrev Shell := Fin 8
abbrev Width := Fin 5
abbrev Site := Fin 25
abbrev Anchor := Fin 15
abbrev Face := Finset Site

def outer (i : Nat) : Site := ⟨i%15,by omega⟩
def shell (i : Shell) : Site := ⟨15+i.val,by have := i.isLt; omega⟩
def deep (b : Bool) : Site := if b then 23 else 24
def fanSize (i : Shell) : Nat := if i=3 then 1 else 2
def ownerStart (i : Shell) : Nat := 13 + 2 * i.val - (if 3 < i.val then 1 else 0)
def pair (a : Anchor) : Finset Site := {outer a.val,outer (a.val+1)}

def ringFaces : List Face :=
  (List.finRange 8).flatMap fun i =>
    ([( {outer (ownerStart i+fanSize i),shell i,shell (i+1)} : Face)] ++
      (List.range (fanSize i)).map (fun j => {outer (ownerStart i+j),outer (ownerStart i+j+1),shell i}))

def faces (s : Shell) (l : Width) : Finset Face :=
  (ringFaces ++ (List.finRange 8).map (fun i =>
      {shell i,shell (i+1),deep (decide ((i.val+8-s.val)%8 < l.val+2))}) ++
      [{shell s,23,24},{shell (s + Fin.ofNat 8 (l.val + 2)),23,24}]).toFinset

def canonicalFace (k : Fin 12) (j : Fin 33) : Face :=
  ((List.finRange 3).map fun t =>
    let e : Fin 129 := ⟨30+3*j.val+t.val,by have := j.isLt; have := t.isLt; omega⟩
    Fin.ofNat 25 ((ends k e).2.val - 15)).toFinset

def allowed (k : Fin 12) (x y : SourceNode) : Bool :=
  match x,y with
  | .anchor a,.center i => decide (i ∈ pair a)
  | .face f,.center i => decide (i ∈ canonicalFace k f)
  | _,_ => false

def rodCheck (k : Fin 12) (e : Fin 129) : Bool :=
  allowed k (sourceNode (ends k e).1) (sourceNode (ends k e).2)

/-- A light incidence check on the twelve canonical networks, without any
geometric permutations or energy arithmetic. -/
theorem canonical_rods : (List.finRange 12).all (fun k => (List.finRange 129).all (rodCheck k)) =
    true := by native_decide

def moveAnchor (flip : Bool) (i : Anchor) : Anchor := if flip then 8-i else i

def moveSite (flip swap : Bool) (v : Site) : Site :=
  if v.val < 15 then (if flip then outer (24-v.val) else v)
  else if v.val < 23 then (if flip then shell (Fin.ofNat 8 ((14 - (v.val - 15)) % 8)) else v)
  else if swap then Fin.ofNat 25 (47 - v.val) else v

theorem involutive : ∀ (r d : Bool) (i : Site),
    moveSite r d (moveSite r d i) = i := by decide +kernel

def siteEmbedding (r d : Bool) : Site ↪ Site where
  toFun := moveSite r d
  inj' := fun a b h => (involutive r d a).symm.trans
    ((congrArg (moveSite r d) h).trans (involutive r d b))

theorem pair_move : ∀ (r d : Bool) (a : Anchor) (i : Site), i ∈ pair a →
    moveSite r d i ∈ pair (moveAnchor r a) := by decide +kernel

def frame (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (r : Bool) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15 :=
  ⟨⟨m.index (moveAnchor r 0).val,m.index_lt _⟩,Bool.xor m.reversed r⟩

theorem frame_index (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (r : Bool) (i : Anchor) :
    (frame m r).index i.val = m.index (moveAnchor r i).val := by
  have allIndices : ∀ (a : Anchor) (s r : Bool) (j : Anchor),
      (frame ⟨a,s⟩ r).index j.val = (DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index ⟨a,s⟩ (moveAnchor r j).val) := by
    decide +kernel
  exact allIndices m.shift m.reversed r i

structure Route where
  graph : Fin 12
  flip : Bool
  swap : Bool
  deriving Inhabited

def routeCheck (s : Shell) (l : Width) (r : Route) : Bool :=
  (List.finRange 33).all fun j =>
    decide ((canonicalFace r.graph j).image (moveSite r.flip r.swap) ∈ faces s l)

end DiskCovering.N25.Lower.B15.DoubleFan.Balanced
