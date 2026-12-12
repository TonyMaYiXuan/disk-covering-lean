module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedBook

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalPrices
open DiskCovering.Geometry.Basic (length)
open MarkedEars.MarkedLayout DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod Rings.RingMesh Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks
open scoped Fin.NatCast

structure Role where
  coarse : Nat×Nat
  names : List (List Nat)
  group : Nat
  deriving Inhabited

def role (w : Code 11) (i : Fin 11) (typ side group : Nat) (base extra : List Nat) : Role:=
  let n:=advance w i
  ⟨(typ,side),[base,base++[n],base++[n,advance w (i-1),advance w (i+1)]++extra],8*typ+group⟩

def features (w : Code 11) (ts : List Triangle) : List Role:=
  let shell:=List.finRange 11
  let pos:=shell.flatMap fun i=>(List.range (advance w i)).map (i,·)
  let anchors:=pos.flatMap fun (i,j)=>(List.range 2).map fun l=>
    role w i 0 l (advance w i) [0,i.val,j,advance w i-1-j,l] []
  let rim:=shell.flatMap fun i=>(List.range 3).map fun l=>
    role w i 1 l (min 4 (advance w i+advance w (i+1))) [1,i.val,l,advance w i,advance w (i+1)] []
  let center:=ts.zipIdx.flatMap fun ((a,b,c),j)=>
    let corners:=[a,b,c]
    let shallow:=corners.filter (fun v=>decide (v.val<11))
    corners.zipIdx.map fun (v,slot)=>
      let i:Fin 11:=if v.val<11 then (v.val:Fin 11) else ((shallow.headD 0).val:Fin 11)
      role w i 2 slot (3-shallow.length) [2,j,slot] (shallow.map fun u=>advance w (u.val:Fin 11))
  let outside:=pos.flatMap fun (i,j)=>(List.range 3).map fun slot=>
    role w i 3 slot (advance w i) [3,i.val,j,advance w i-1-j,slot] []
  anchors++rim++center++outside

structure Observation where
  widths : List Nat
  weight : List Nat
  deriving Inhabited
abbrev SumCount:=(Nat×Nat)
structure Table where
  coarse : Std.HashMap (Nat×Nat) SumCount
  names : Std.HashMap (Nat×List Nat) SumCount
  deriving Inhabited

def add {α : Type} [BEq α] [Hashable α] (t : Std.HashMap α SumCount) (key : α) (x : Nat) :=
  let (v,n):=t.getD key (0,0)
  t.insert key (v+10*x,n+1)

def trained (fs : List Triangle) (examples : List Observation) : Table:=
  examples.foldl (init:=⟨{},{}⟩) fun t row=>
    ((features (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode row.widths) fs).zip row.weight).foldl (fun a (f,x)=>
      ⟨add a.coarse f.coarse x,f.names.zipIdx.foldl (fun h (s,i)=>add h (i,s) x) a.names⟩) t

def quote (t : Table) (r : Role) : Nat:=
  let (v,n):=t.coarse.getD r.coarse (0,0)
  let prior:=if n=0 then 10000 else v/n
  max 4 (r.names.zipIdx.foldl (fun old (s,i)=>
    let (x,q):=t.names.getD (i,s) (0,0)
    let shrink:=[3,4,6].getD i 6
    if q≥(if i=2 then 2 else 1) then
      let rate:=(x+q/2)/q
      (rate*q+old*shrink)/(q+shrink)
    else old) prior)

structure Selector where
  scale : List Nat
  /-- When scale is empty the vector consists of the original 157 suggested prices.
      Every accepted physical charge below has denominator 1024. -/
  direct : List Nat
  /-- Empty selects the finite Gram sweep count; otherwise these are 17 signed original charges. -/
  diag : List Int
  depth : Nat
  deriving Inhabited,DecidableEq

/-- Compute the 157 local rate estimates and their compact scale classes once per receiver. -/
def field (raw : List Role) (tab : Table) : List (Nat×Nat):=Id.run do
  let mut groups : List Nat:=[]
  let mut ret : Array (Nat×Nat):=#[]
  for r in raw do
    if !(groups.contains r.group) then groups:=groups++[r.group]
    ret:=ret.push (groups.idxOf r.group,quote tab r)
  return ret.toList

def scales (field : List (Nat×Nat)) (c : Selector) : List Nat:=
  if c.scale.isEmpty then c.direct else
    field.map fun (j,v)=>
      let g:=if c.scale.length=1 then c.scale.headD 10000 else c.scale.getD j 10000
      (v*g+9999)/10000

def rodsAt (field : List (Nat×Nat)) (c : Selector) (up : Bool) : Array Nat:=
  let ws:=scales field c
  let unit:=if c.scale.isEmpty then 10000 else 100000
  let native:=ws.take 67 ++ ws.drop 106 ++ (ws.drop 67).take 39
  (native.map fun x=>if up then (1024*x+unit-1)/unit else (2048*x+unit)/(2*unit)).toArray

def propose (w : Code 11) (fs : List Triangle) (ws : Array Nat) (c : Selector) : MarkedEars.MarkedGram.ZRow:=
  let unit:=if c.scale.isEmpty then 10000 else 100000
  if c.diag.isEmpty then phases w fs ws MarkedEars.MarkedBook.seed c.depth
  else shifted ws ((c.diag.map fun x=>x*(MarkedEars.MarkedGram.grid:Int)/(unit:Int)).toArray)

def alternatives (c : Selector) :=
  c::([2,4,8,16,32,64]:List Nat).filterMap fun k=>
    if c.diag.isEmpty ∧ c.depth=k then none else some {c with diag:=[],depth:=k}

def paid (w : Code 11) (fs : List Triangle) (rates : List (Nat×Nat)) (other : Bool) (c : Selector) :=
  [false,true].any fun up=>
    let ws:=rodsAt rates c up
    (if other then (alternatives c).drop 1 else [c]).any (fun candidate=>accepts w fs ws (propose w fs ws candidate))

theorem paid_sound {w : Code 11} {fs : List Triangle} {rates : List (Nat×Nat)} {other : Bool} {c : Selector}
    (checked : paid w fs rates other c=true) : ∃ws d,accepts w fs ws d=true:=by
  obtain ⟨up,_,trial⟩:=List.any_eq_true.mp checked
  obtain ⟨candidate,_,done⟩:=List.any_eq_true.mp trial
  exact ⟨rodsAt rates c up,_,done⟩

def readObservation : Reader Observation:=fun c=>do
  let (w,c)←readList readNat c
  let (p,c)←readList readNat c
  return (⟨w,p⟩,c)

def readSelector : Reader Selector:=fun c=>do
  let (s,c)←readList readNat c
  let (v,c)←readList readNat c
  let (d,c)←readList readInt c
  let (n,c)←readNat c
  return (⟨s,v,d,n⟩,c)

structure Bank where
  model : Nat
  observations : List Observation
  selectors : List Selector
  deriving Inhabited

def readBank : Reader Bank:=fun c=>do
  let (m,c)←readNat c
  let (xs,c)←readList readObservation c
  let (ys,c)←readList readSelector c
  return (⟨m,xs,ys⟩,c)

def decode (p : Payload):=parse p (readList readBank)
def decoded (p : Payload) (h : (decode p).isSome=true) : DecodedBlock decode:=MarkedEars.MarkedRoles.block decode p h

end DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalPrices
