module

public import DiskCovering.N28.Lower.B17.OneEar.Ports

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Geometry.Basic (length)
open K10.TenChart K10.TenBodies K10.TenOrientation DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open Classification.AnnularReading
open scoped BigOperators

abbrev Edge := Site×Site×ℚ
abbrev Tri := Site×Site×Site
def tagsOf (es : List WeightedEdge):List Edge:=es.map (fun e=>(e.i,e.j,e.weight))
def innerTag (t : Triple):Tri:=(node t.1,node t.2.1,node t.2.2)
def outerTag (J : Marks) (i : Fin 10):Tri:=(port J i,node (shell (i+1)),node (shell i))
def arcs (t : Tri):List Arc:=[⟨t.1,t.2.1,-1⟩,⟨t.2.1,t.2.2,-1⟩,⟨t.2.2,t.1,-1⟩]
def arcList (b : Body) (J : Marks):=(b.faces.flatMap (arcs ∘ innerTag))++(List.ofFn (outerTag J)).flatMap arcs
def incident (s : Site) (t : Tri) : Bool:=s==t.1 || s==t.2.1 || s==t.2.2
def ratio : ℚ:=1/U
def floorA : ℚ:=129903810567/10^11
def sqRadius (p : List (Fin 4)) : ℚ:=2/(3*2^p.length)
def affEdges (J : Marks) (t : Triple) (p : List (Fin 4)) : List Edge:=
  let a:=K10.TenGrid.center (mesh p)
  let u:=1-a.1-a.2
  let z:=ground J
  let v:=node 10
  let b:=node t.1
  let c:=node t.2.1
  [(v,z,u),(b,z,a.1),(c,z,a.2),(v,b,-u*a.1),(v,c,-u*a.2),(b,c,-a.1*a.2)]

structure Spec where
  body : Body
  J : Marks
  located : Bool
  face : Triple
  path : List (Fin 4)
  moment : Bool
  gap : ℚ
deriving Inhabited

def rodShape (b : Body) (J : Marks) (s t : Site):Prop:=
  ∃ i : Fin 10,(t=innerW J i ∧ b.faces[i.val]?.any (fun f=>incident s (innerTag f))=true) ∨
    (t=outerW J i ∧ incident s (outerTag J i)=true)
instance (b J s t):Decidable (rodShape b J s t):=by unfold rodShape; infer_instance

def normShape (J : Marks) (e : List Edge) (c : ℚ):Prop:=
  (∃i : Fin 10,e=[(port J i,ground J,-1)] ∧ c= -((ratio-1)^2)) ∨
  (∃i : Fin 10,e=[(node (shell i),ground J,-1)] ∧ c= -((ratio-3)^2)) ∨
  (e=[(node 10,ground J,1)] ∧ c=1) ∨
  ((∃ i : Node,e=[(node i,ground J,1)]) ∨ (∃ i : Fin 10,e=[(port J i,ground J,1)])) ∧ c=ratio^2-1
instance (J e c):Decidable (normShape J e c):=by unfold normShape; infer_instance

def simple (s : Spec):Charge→Bool
 | .rod a b _ l=>decide (l=1 ∧ rodShape s.body s.J a b)
 | .weightedArea as _ cap es=>decide (as=[] ∧ (normShape s.J (tagsOf es) cap ∨
    (s.located=true ∧ tagsOf es=affEdges s.J s.face s.path ∧ cap=(sqRadius s.path)^2)))
 | _=>false

def moments (J : Marks):List Edge:=((List.finRange 10).filter (fun i=>i-1∉J)).map (fun i=>(port J i,ground J,-1))
def subcap (J : Marks):ℚ:= - (130-(J.card:ℚ)*(ratio-1)^2)
def tail (s : Spec) : List Charge→Bool
 | [.upperArea as _ c,.upperNorm a _ h]=>decide (s.moment=false ∧ as=arcList s.body s.J ∧
    c=s.gap-20*floorA ∧ a=ground s.J ∧ h=0)
 | [.weightedArea as w c es,.upperArea as' v c',.upperNorm a _ h]=>decide
    (s.moment=true ∧ as=[] ∧ tagsOf es=moments s.J ∧ c=subcap s.J ∧ 50*w=3*v ∧
     as'=arcList s.body s.J ∧ c'=s.gap-20*floorA ∧ a=ground s.J ∧ h=0)
 | _=>false

def chargeCount (s : Spec):Nat:=if s.moment then 3 else 2
def inspect (s : Spec) (r : Row):Bool:=
  let n:=r.charges.length-chargeCount s
  (r.charges.take n).all (simple s) && tail s (r.charges.drop n) &&
    decide (s.J.card≤4 ∧ (s.located=true → (∀ t∈[(mesh s.path).a,(mesh s.path).b,(mesh s.path).c],
      K10.TenGrid.radiusAt (K10.TenGrid.center (mesh s.path)) t≤sqRadius s.path)))
end DiskCovering.N28.Lower.B17.OneEar.Core
