module

public import DiskCovering.N28.Lower.B15.ManyChart

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManyShapes
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Classification
open Classification.OneDeepPatch DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open DiskCovering.N28.Lower.B15.ManyChart (Node Tile)
open DiskCovering.N28.Lower.B15.ManyNodes (Triple series)
open scoped BigOperators

inductive Kind | separator | pair | triangle deriving DecidableEq, Inhabited, Repr
structure Shape where
  kind : Kind
  u : Nat
  s : Nat
  z : Nat := 0
  link : Nat := 0
  deriving DecidableEq, Inhabited, Repr
structure Mark where
  shape : Shape
  p : Node := 0
  q : Node := 0
  t : Node := 0
  deriving DecidableEq, Inhabited, Repr

def cycle (k u s : Nat) := (List.range (s+1)).map (fun j=>Fin.ofNat 13 ((u+j)%k))
def node (k : Nat) := Fin.ofNat 13 k
def place (k : Nat) (M : Mark) (i : Node) : Node :=
  if i.val<k then i else if i.val=k then M.p else if i.val=k+1 then M.q else M.t
def deepCount (s : Shape) : Nat := match s.kind with | .separator=>0 | .pair=>2 | .triangle=>3
def ends (k : Nat) (s : Shape) : List (List Node) :=
  let a:=node (s.u%k)
  let b:=node ((s.u+s.s)%k)
  let p:=node k
  let q:=node (k+1)
  let t:=node (k+2)
  match s.kind with
  | .separator => [[a,b]]
  | .pair => [[a,p,q],[b,q,p]] ++
      (if s.link=0 then [] else [[a,node ((s.u+s.link)%k),p]] ++ (if s.link=2 then [cycle k s.u 2] else []))
  | .triangle => [[a,p,t],[node s.s,q,p],[node s.z,t,q],[p,q,t]]

structure Cut where
  polygon : List Node
  count : Nat
  complement : Bool := false
  deriving DecidableEq, Inhabited

def cuts (k : Nat) (s : Shape) : List Cut :=
  let v:=(s.u+s.s)%k
  let p:=node k
  let q:=node (k+1)
  let t:=node (k+2)
  match s.kind with
  | .separator=>[⟨cycle k s.u s.s,s.s+1,false⟩,⟨cycle k v (k-s.s),23-k-s.s,true⟩]
  | .pair=>[⟨cycle k s.u s.s++[p],s.s,false⟩,⟨cycle k v (k-s.s)++[q],k-s.s+(if k=10 then 2 else 0),false⟩] ++
      (if 1<s.link then [⟨cycle k s.u s.link,s.link-1,false⟩] else [])
  | .triangle=>[⟨cycle k s.u (s.s-s.u)++[p],s.s-s.u,false⟩,⟨cycle k s.s (s.z-s.s)++[q],s.z-s.s,false⟩,
      ⟨cycle k s.z (k+s.u-s.z)++[t],k+s.u-s.z,false⟩]

def arcs (l : List Node) (sgn : Int) : List Arc :=
  (l.zip (l.rotate 1)).map (fun (a,b)=>⟨DiskCovering.N28.Lower.B15.ManyNodes.site a,DiskCovering.N28.Lower.B15.ManyNodes.site b,sgn⟩)
def rimArcs (k : Nat) := arcs ((List.range k).map node) 1
def emitted (k : Nat) (s : Shape) (c : Cut) := if c.complement then rimArcs k ++ arcs (cycle k s.u s.s) (-1) else arcs c.polygon 1
def priced (k : Nat) (M : Mark) (c : Cut) := if c.complement then rimArcs k ++ arcs ((cycle k M.shape.u M.shape.s).map (place k M)) (-1)
  else arcs (c.polygon.map (place k M)) 1
def vertices (t : Triple) := [t.1,t.2.1,t.2.2]
def tri (t : Triple) := arcs (vertices t) 1
def sides (t : Triple) := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]
def freeVertex (f : Tile) (a b : Node) : Node :=
  (f.erase a |>.erase b |>.sort (·≤·)).headD 0
def start (X : List Tile) (a b : Node) : Option Triple := do
  let f←X.find? (fun f=>decide (a∈f ∧ b∈f))
  return (a,b,freeVertex f a b)
def spread (X : List Tile) (wall : List (Node×Node)) (n : Nat) (queue : List Triple) (seen : List Triple) : List Triple :=
  match n,queue with
  | 0,_ => seen
  | _,[] => seen
  | n+1,f::rest =>
    let hit:=seen.any (fun t=>decide (DiskCovering.N28.Lower.B15.ManyNodes.corners t=DiskCovering.N28.Lower.B15.ManyNodes.corners f))
    if hit then spread X wall n rest seen else
    let more:=(sides f).filterMap fun (a,b)=>do
      if (a,b)∈wall ∨ (b,a)∈wall then none else
      let next←X.find? (fun t=>decide (a∈t ∧ b∈t ∧ t≠DiskCovering.N28.Lower.B15.ManyNodes.corners f))
      return (b,a,freeVertex next a b)
    spread X wall n (rest++more) (f::seen)
def fill (X : Finset Tile) (l : List Node) :=
  let xs:=series X
  match l with
  | a::b::_ => spread xs (l.zip (l.rotate 1)) 60 ((start xs a b).toList) []
  | _ => []

private def fillSeries (xs : List Tile) (l : List Node) :=
  match l with
  | a::b::_ => spread xs (l.zip (l.rotate 1)) 60 ((start xs a b).toList) []
  | _ => []

def moveSite (k : Nat) (M : Mark) (a : Site) := DiskCovering.N28.Lower.B15.ManyNodes.site (place k M (node (a.val-30)))
def moveArc (k : Nat) (M : Mark) (a : Arc) : Arc := ⟨moveSite k M a.i,moveSite k M a.j,a.sign⟩
def legitimate (k : Nat) (s : Shape) (a : Site) := 30≤a.val ∧ a.val<30+k+deepCount s
instance (k : Nat) (s : Shape) (a : Site) : Decidable (legitimate k s a) := by unfold legitimate; infer_instance

def safe (k : Nat) (M : Mark) (X : Finset Tile) : Bool :=
  let s:=M.shape
  (ends k s).all (fun l=>l.all (fun v=>decide (v.val<k+deepCount s)) && (series X).any (fun f=>l.all (fun v=>decide (place k M v∈f)))) &&
  (cuts k s).all (fun c=>
    let fs:=fill X (c.polygon.map (place k M))
    decide ((emitted k s c).map (moveArc k M)=priced k M c) &&
    (emitted k s c).all (fun a=>decide (legitimate k s a.i ∧ legitimate k s a.j)) &&
    decide (fs.length≤c.count) && fs.all (fun t=>decide (DiskCovering.N28.Lower.B15.ManyNodes.corners t∈X)) &&
    B16.LowDegree.PortBalance.agrees (priced k M c) (fs.flatMap tri))
@[no_expose] def safeCached (k : Nat) (M : Mark) (X : Finset Tile) : Bool :=
  let s := M.shape
  let xs := series X
  (ends k s).all (fun l=>l.all (fun v=>decide (v.val<k+deepCount s)) && xs.any (fun f=>l.all (fun v=>decide (place k M v∈f)))) &&
  (cuts k s).all (fun c=>
    let fs := fillSeries xs (c.polygon.map (place k M))
    let chain := emitted k s c
    let expected := priced k M c
    decide (chain.map (moveArc k M)=expected) &&
    chain.all (fun a=>decide (legitimate k s a.i ∧ legitimate k s a.j)) &&
    decide (fs.length≤c.count) && fs.all (fun t=>decide (DiskCovering.N28.Lower.B15.ManyNodes.corners t∈X)) &&
    B16.LowDegree.PortBalance.agrees expected (fs.flatMap tri))

@[csimp] theorem safe_eq_cached : safe = safeCached := by
  funext k M X
  rfl

def ports (k : Nat) (s : Shape) :=
  match s.kind with
  | .separator=> "sep."++toString s.u++"."++toString s.s
  | .pair=> (if k=10 then "leaf." else "dd.")++toString s.u++"."++toString s.s ++
      (if s.link=0 then "" else "."++toString s.link)
  | .triangle=> "tri."++toString s.u++"."++toString s.s++"."++toString s.z
def stripLink (s : Shape) := {s with link:=0}
def key (k : Nat) (c : Nat) (s : Shape) :=
  let tag:=":"++ports k s
  c*256^tag.toList.length+DiskCovering.N28.Lower.Energy.Area.BandWords.ascii tag

def packed (k : Nat) (s : Shape) : Prop := s.u<k ∧
  match s.kind with
  | .separator => (s.s=3 ∨ (k=11 ∧ s.s=4)) ∧ s.z=0 ∧ s.link=0
  | .pair => 2≤s.s ∧ s.s≤(if k=10 then 8 else 5) ∧ s.z=0 ∧
      (s.link=0 ∨ (k=11 ∧ s.u=6 ∧ s.s=5 ∧ 1≤s.link ∧ s.link<s.s))
  | .triangle => k=10 ∧ s.u<s.s ∧ s.s<s.z ∧ s.z<k ∧ s.link=0
instance (k : Nat) (s : Shape) : Decidable (packed k s) := by cases s with | mk kind u s z link=>cases kind <;> unfold packed <;> infer_instance

def descriptors (k : Nat) : List Shape:=
  (List.range k).flatMap fun u=>
    [Shape.mk .separator u 3 0 0,Shape.mk .separator u 4 0 0].filter (fun s=>decide (packed k s)) ++
    ((List.range' 2 (if k=10 then 7 else 4)).flatMap fun a=>
      [Shape.mk .pair u a 0 0]++(if k=11 ∧ u=6 ∧ a=5 then (List.range' 1 4).map (fun l=>Shape.mk .pair u a 0 l) else [])) ++
    (if k=10 then (List.range k).flatMap (fun v=>(List.range k).filterMap (fun z=> if u<v ∧ v<z then some ⟨.triangle,u,v,z,0⟩ else none)) else [])

def deepList (k : Nat) := (List.range' k (13-k)).map node
def labels (k : Nat) (s : Shape) : List Mark :=
  match s.kind with
  | .separator=>[⟨s,0,0,0⟩]
  | .pair=>(deepList k).flatMap (fun p=>(deepList k).filterMap (fun q=>if p=q then none else some ⟨s,p,q,0⟩))
  | .triangle=>(deepList k).flatMap (fun p=>(deepList k).flatMap (fun q=>(deepList k).filterMap
      (fun t=>if p=q ∨ p=t ∨ q=t then none else some ⟨s,p,q,t⟩)))
def shellPorts (k : Nat) (X : List Tile) (p q : Node) := X.filterMap fun f=>
  if p∈f ∧ q∈f then
    let j:=freeVertex f p q
    if j.val<k then some j.val else none
  else none
def candidates (k : Nat) (X : Finset Tile) : List Mark :=
  let fs:=series X
  let sep:=(List.range k).flatMap (fun u=>[3,4].filterMap (fun s=>
    if (k=10 ∧ s=4) ∨ !(fs.any (fun f=>decide (node u∈f ∧ node ((u+s)%k)∈f))) then none else
    some ⟨⟨.separator,u,s,0,0⟩,0,0,0⟩))
  let pair:=(deepList k).flatMap fun p=>(deepList k).flatMap fun q=>
    if p=q then [] else
    let ports:=shellPorts k fs p q
    ports.flatMap (fun u=>ports.flatMap (fun v=>
      let s:=(v+k-u)%k
      let basic:Shape:=⟨.pair,u,s,0,0⟩
      if ¬packed k basic then [] else if k=11 ∧ u=6 ∧ s=5 then
        (List.range' 1 4).map (fun l=>Mark.mk {basic with link:=l} p q 0)
      else [Mark.mk basic p q 0]))
  let middle:=if k≠10 ∨ ({node k,node (k+1),node (k+2)}:Tile)∉X then [] else
    (labels k ⟨.triangle,0,1,2,0⟩).filterMap fun M=>do
      let u←(shellPorts k fs M.p M.t).head?
      let v←(shellPorts k fs M.q M.p).head?
      let z←(shellPorts k fs M.t M.q).head?
      if u<v ∧ v<z then return {M with shape:=⟨.triangle,u,v,z,0⟩} else none
  sep++pair++middle
def fit (k : Nat) (X : Finset Tile) (M : Mark) := M.shape∈descriptors k ∧
  safe k M X=true ∧ (M.shape.kind=.pair ∧ k=11 ∧ M.shape.u=6 ∧ M.shape.s=5 →
    0<M.shape.link ∧ safe k {M with shape:=stripLink M.shape} X=true)
instance (k : Nat) (X : Finset Tile) (M : Mark) : Decidable (fit k X M) := by unfold fit; infer_instance

end DiskCovering.N28.Lower.B15.ManyShapes
