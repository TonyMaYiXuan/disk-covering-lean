module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxTotal
@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog
open scoped Fin.NatCast

/-- Only local roles, edge tariffs, and a shared support are stored.
The twenty-four original tiles and all signed occurrences are recomputed. -/
abbrev Finger := Nat × Int
structure Recipe where
  fingers : List Finger
  cornerOrder : List Nat
  ref : Nat
  deriving DecidableEq,Inhabited
structure Profile where
  degX : Nat
  degY : Nat
  ax : Int
  ay : Int
  px : Int
  py : Int
  edges : List (Nat×Int)
  localRows : List Recipe
  deriving Inhabited

def kind (i : Site) : Nat := if i=deepIndex 0 then 2 else if i=deepIndex 1 then 3 else if tip i then 0 else 1
def letters (vs : List Nat) : Nat := (vs.mergeSort (fun a b=>decide (a≤b))).foldl (fun n a=>4*n+a) 0
def pointsOf (t : Tile) : List Site := (List.finRange 24).filter (fun i=>decide (i∈t))
def tileKey (t : Tile) := letters ((pointsOf t).map kind)
def edgeKey (a b : Site) (u v : Nat) := (letters [kind a,kind b]*64+min u v)*64+max u v

def transfer (Q : Profile) (ts : Finset Tile) (t : Tile) (a b : Site) : Int :=
  let u:=tileKey t
  ∑s∈ts, if a∈s ∧ b∈s then
    let v:=tileKey s
    if u=v then 0 else
      let k:=edgeKey a b u v
      let d:=((Q.edges.find? (fun p=>decide (p.1=k))).map Prod.snd).getD 0
      if u<v then d else -d
  else 0

def facePay (Q : Profile) (ts : Finset Tile) (t : Tile) : Option FacePayment := do
  let [i,j,k]:=pointsOf t | none
  let rows := [(i,transfer Q ts t j k),(j,transfer Q ts t i k),(k,transfer Q ts t i j)]
  let id (e : Site × Int) := (kind e.1,e.2)
  let sorted:=rows.mergeSort (fun a b=>decide ((id a).1 < (id b).1 ∨ (id a).1 = (id b).1 ∧ (id a).2 ≤ (id b).2))
  let recipe←Q.localRows.find? (fun r=>decide (r.fingers=sorted.map id))
  let [p,q,r]:=recipe.cornerOrder | none
  let (x,a)←sorted[p]?
  let (y,b)←sorted[q]?
  let (z,c)←sorted[r]?
  return ⟨x,y,z,a,b,c,recipe.ref⟩

def ordered (m : Fin 1038) : List Tile :=
  let ts:=innerFaces m
  let v (i : Fin 13) : Site:=Fin.castAdd 11 i
  let central:=(List.finRange 13).flatMap fun i=>(List.finRange 13).flatMap fun j=>
    if i<j then (List.finRange 13).filterMap fun k=>
      if j<k ∧ {v i,v j,v k}∈ts then some {v i,v j,v k} else none
    else []
  (central++(List.finRange 11).map cap).mergeSort (fun a b=>decide (pointsOf a≤pointsOf b))

def candidate (Q : Profile) (m : Fin 1038) (ear : Bool) : Option Payment := do
  let ts:=tiles m
  let rs←(ordered m).mapM (facePay Q ts)
  return ⟨m,if ear then 2 else 1,((Q.degX-4:Nat):Fin 6),((Q.degY-4:Nat):Fin 6),
    Q.ax,Q.ay,Q.px,Q.py,rs⟩

def coverage (bank : List Profile) (m : Fin 1038) (ear : Bool) : Bool :=
  let x:=(incident m 0).card
  let y:=(incident m 1).card
  decide (max x y≤(if ear then 8 else 9)) &&
    bank.any fun profile=>decide (profile.degX=x ∧ profile.degY=y) &&
      (candidate profile m ear).any (fun B=>decide (B.model=m ∧ permit B ear) && check B)

theorem hit {bank : List Profile} {m : Fin 1038} {ear : Bool} (yes : coverage bank m ear=true) :
    ∃B : Payment,B.model=m ∧ permit B ear ∧ check B=true := by
  obtain ⟨q,_,h⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
  have a:=(Bool.and_eq_true_iff.mp h).2
  cases found:candidate q m ear with
  | none => simp [found] at a
  | some b =>
    change (candidate q m ear).any _=true at a
    rw [found] at a
    change (decide (b.model=m ∧ permit b ear) && check b)=true at a
    obtain ⟨g,ok⟩:=Bool.and_eq_true_iff.mp a
    exact ⟨b,(of_decide_eq_true g).1,(of_decide_eq_true g).2,ok⟩

end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
