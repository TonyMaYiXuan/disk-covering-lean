module

public import DiskCovering.N28.Lower.B17.Several.NineGrid
public import DiskCovering.N28.Lower.B17.OneEar.Shape

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open K10.TenBodies (Body)
open K10.TenOrientation (Triple)
open DiskCovering.N28.Lower.B17.Several.NineChart (Node sh)
open OneEar.Core (Edge Tri tagsOf arcs incident ratio floorA)

structure Spec where
  body : Body
  face : Option Triple
  near : Node
  path : List (Fin 4)
deriving Inhabited, DecidableEq

def nodeAt (i : Node):Site:=siteAt i.val
def portAt (i : Fin 9):Site:=siteAt (11+i.val)
def innerW (i : Fin 11):Site:=siteAt (20+i.val)
def outerW (i : Fin 9):Site:=siteAt (31+i.val)
def ground : Site:=40
def inner (t : Triple):Tri:=(nodeAt t.1,nodeAt t.2.1,nodeAt t.2.2)
def outside (i : Fin 9):Tri:=(portAt i,nodeAt (sh (i+1)),nodeAt (sh i))
def insideArcs (b : Body):=b.faces.flatMap (arcs ∘ inner)
def chain (b : Body):=insideArcs b++(List.ofFn outside).flatMap arcs
def contour : List Arc:=List.ofFn (fun i : Fin 9=>(⟨nodeAt (sh i),nodeAt (sh (i+1)),-1⟩:Arc))

def affineEdges (t : Triple) (p : List (Fin 4)):List Edge:=
  let a:=K10.TenGrid.center (mesh p)
  let u:=1-a.1-a.2
  let v:=nodeAt t.1
  let b:=nodeAt t.2.1
  let c:=nodeAt t.2.2
  [(v,ground,u),(b,ground,a.1),(c,ground,a.2),(v,b,-u*a.1),(v,c,-u*a.2),(b,c,-a.1*a.2)]

def legShape (b : Body) (s t : Site):Prop:=
  (∃ i : Fin 11,t=innerW i ∧ b.faces[i.val]?.any (fun f=>incident s (inner f))=true) ∨
  (∃ i : Fin 9,t=outerW i ∧ incident s (outside i)=true)
instance (b s t):Decidable (legShape b s t):=by unfold legShape;infer_instance

def radial (n : Node) (e : List Edge) (c : ℚ):Prop:=
  (∃i : Fin 9,e=[(portAt i,ground,-1)] ∧ c= -((ratio-1)^2)) ∨
  (∃i : Fin 9,e=[(nodeAt (sh i),ground,-1)] ∧ c= -((ratio-3)^2)) ∨
  (e=[(nodeAt n,ground,1)] ∧ c=1) ∨
  ((∃i : Node,e=[(nodeAt i,ground,1)]) ∨ (∃i : Fin 9,e=[(portAt i,ground,1)])) ∧ c=ratio^2-1
instance (n e c):Decidable (radial n e c):=by unfold radial;infer_instance

def allowed (debt : ℚ) (s : Spec):Charge→Bool
 | .rod a b _ l=>decide (l=1 ∧ legShape s.body a b)
 | .weightedArea as _ cap es=>decide (as=[] ∧ (radial s.near (tagsOf es) cap ∨ s.face.any
      (fun t=>decide (tagsOf es=affineEdges t s.path ∧ cap=(sqRadius s.path)^2))=true))
 | .upperArea as _ cap=>decide (as=chain s.body ∧ debt-20*floorA≤cap)
 | .upperNorm i _ c=>decide (i=ground ∧ c=0)
 | _=>false

def inspect (debt : ℚ) (s : Spec) (r : Row):Bool:=r.charges.all (allowed debt s)
end DiskCovering.N28.Lower.B17.Several.Nine
