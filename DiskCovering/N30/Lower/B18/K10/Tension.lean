module

public import DiskCovering.N30.Lower.B18.K10.ConvexSupport

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension
open DiskCovering.Geometry.Basic (blend)
open Planar.Phases.B18Actual.PhaseBounds Planar.Phases.B18Actual.PhaseLines Four.B18Actual.FourPrice Four.B18Actual.FourCircle Chords.B18Actual.TenChordSupport DiskCovering.N30.Lower.B18.K10.B18Actual.TenConvexSupport

structure Piece where
  offer : Offer
  start : Int
  deriving Inhabited

def derivative (p : Offer) := (line p).slope

/-- Increasing slopes, with intersections rounded toward positive infinity.
The hull proposes where to send force; the final proof uses the original
two affine minorants and their explicit nonnegative mixture. -/
def push (p : Offer) : List Piece→List Piece
  | []=>[⟨p,-10^12⟩]
  | v::vs=>
    let diff:=derivative p-derivative v.offer
    if diff≤0 then (if offset p>offset v.offer then push p vs else v::vs) else
      let next:= -(-(1000*(offset v.offer-offset p))/diff)
      if next≤v.start then push p vs else ⟨p,next⟩::v::vs

def hull (M : Matrix) (a : Chord) :=
  let l:=(Planar.Phases.B18Actual.PhaseBounds.lower M a/1000).toNat
  let h:=(-(-(upper M a)/1000)).toNat
  let pts:=(0::sites l h).mergeSort (fun u v=>decide ((slope u).1≤(slope v).1))
  (pts.foldl (fun s k=>push ⟨l,h,k⟩ s) []).reverse
structure Arc where
  first : Nat
  last : Nat
  cap : Int
  fare : Int
  used : Int
  group : Nat
  deriving Inhabited
abbrev Flow:=Array Arc

def hinges (x : Array Int) (a : Chord) (g : Nat) : List Piece→List Arc
  | []=>[]
  | [_]=>[]
  | u::v::ys=>
    let i:=(src a.val).val
    let j:=(dst a.val).val
    let cap:=(g:Int)*(derivative v.offer-derivative u.offer)
    let fee:=v.start-wrapTick a
    ⟨i,j,cap,fee,(if fee+x.getD i 0-x.getD j 0<0 then cap else 0),a.val⟩::hinges x a g (v::ys)

def add (x : Array Int) (i : Nat) (n : Int) := x.set! i (x.getD i 0+n)
def supply (f : Flow) (g : Chord→Nat) (pool : Array (List Piece)) :=
  let start:=(List.finRange 153).foldl (fun x a=>
    let v:=(g a:Int)*derivative (((pool.getD a.val []).headD default).offer)
    add (add x (src a.val).val (-v)) (dst a.val).val v) (Array.replicate 18 0)
  f.foldl (fun x r=>add (add x r.first (-r.used)) r.last r.used) start

def arcs (M : Matrix) (g : Chord→Nat) (pool : Array (List Piece)) (p : Array Int) :=
  let f:=((List.finRange 153).flatMap fun a=>hinges p a (g a) (pool.getD a.val [])).toArray
  let cap:=(supply f g pool).foldl (fun v d=>v+|d|) 1
  let ds:=(List.finRange 18).flatMap fun i=>(List.finRange 18).filterMap fun j=>
    if i=j then none else some (⟨i.val,j.val,cap,val M i j,0,153⟩:Arc)
  f++ds.toArray

structure Step where
  idx : Nat
  dir : Bool
  fee : Int
  deriving Inhabited

def offer (graph : Array (Option Step)) (i j k : Nat) (dir : Bool) (fee : Int) :=
  let index:=18*i+j
  match graph.getD index none with
  | some s=>if s.fee≤fee then graph else graph.set! index (some ⟨k,dir,fee⟩)
  | none=>graph.set! index (some ⟨k,dir,fee⟩)
def residual (f : Flow) := Id.run do
  let mut graph:=Array.replicate 324 (none:Option Step)
  for k in [:f.size] do
    let e:=f.getD k default
    if e.used<e.cap then graph:=offer graph e.first e.last k true e.fare
    if 0<e.used then graph:=offer graph e.last e.first k false (-e.fare)
  return graph
structure State where
  net : Array Int
  x : Array Int
  flows : Flow
def improve (s : State) (source : Nat) : Option State:=do
  let graph:=residual s.flows
  let inf:Int:=10^16
  let mut dist:=(Array.replicate 18 inf).set! source 0
  let mut openQ:=dist
  let mut prev:=Array.replicate 18 (none:Option (Nat×Step))
  let mut sink:=18
  for _ in [:18] do
    let mut node:=18
    let mut fee:=inf
    for i in [:18] do
      if openQ.getD i inf<fee then
        node:=i
        fee:=openQ.getD i inf
    if node=18 then return ←none
    openQ:=openQ.set! node (inf+1)
    if s.net.getD node 0<0 then
      sink:=node
      break
    for j in [:18] do
      if openQ.getD j (inf+1)≤ inf then
        if let some e:=graph.getD (18*node+j) none then
          let trial:=fee+e.fee+s.x.getD node 0-s.x.getD j 0
          if trial<dist.getD j inf then
            openQ:=openQ.set! j trial
            dist:=dist.set! j trial
            prev:=prev.set! j (some (node,e))
  if sink=18 then return ←none
  let mut path:List Step:=[]
  let mut qty:=min (s.net.getD source 0) (-(s.net.getD sink 0))
  let mut j:=sink
  for _ in [:18] do
    if j=source then break
    let (i,e) ← prev.getD j none
    let row:=s.flows.getD e.idx default
    qty:=min qty (if e.dir then row.cap-row.used else row.used)
    path:=e::path
    j:=i
  if j≠source ∨ qty≤0 then return ←none
  let f:=path.foldl (fun (v:Flow) e=>
    let row:=v.getD e.idx default
    v.set! e.idx {row with used:=row.used+(if e.dir then qty else -qty)}) s.flows
  let x:=Array.ofFn fun i : Fin 18=>s.x.getD i.val 0+min (dist.getD sink inf) (dist.getD i.val inf)
  return ⟨add (add s.net source (-qty)) sink qty,x,f⟩

def iterate : Nat→State→State
  | 0,s=>s
  | n+1,s=>match (List.range 18).find? (fun j=>decide (0<s.net.getD j 0)) with
    | none=>s
    | some j=>match improve s j with | none=>s | some out=>iterate n out

def mix (g : Nat) (target : Int) : List Piece→Blend
  | []=>default
  | [v]=>⟨v.offer,v.offer,0⟩
  | u::v::ts=>
    let a:=derivative u.offer
    let b:=derivative v.offer
    if target≤(g:Int)*b ∧ a<b then
      ⟨u.offer,v.offer,((target-(g:Int)*a: Int):ℚ)/((b-a:Int):ℚ)⟩
    else mix g target (v::ts)

def certificate (M : Matrix) (g : Chord→Nat) :=
  let H:=Array.ofFn (hull M)
  let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.center M
  let F:=arcs M g H x
  let s:=iterate (12*F.size+1) ⟨supply F g H,x,F⟩
  let force:=Array.ofFn fun a : Chord=>(g a:Int)*derivative (((H.getD a.val []).headD default).offer)
  let (coeff,route):=s.flows.foldl (fun (state:Array Int×Array Int) e=>
    if e.group<153 then (add state.1 e.group e.used,state.2)
    else (state.1,add state.2 (18*e.first+e.last) e.used)) (force,Array.replicate 324 0)
  let blend:=Array.ofFn (fun a : Chord=>mix (g a) (coeff.getD a.val 0) (H.getD a.val []))
  let dual:=Array.ofFn fun a : Chord=>
    let i:=(src a.val).val
    let j:=(dst a.val).val
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFlow.entry route i j-DiskCovering.N30.Lower.B18.K10.B18Actual.TenFlow.entry route j i
  (blend,dual)
def passes (M : Matrix) (g : Chord→Nat) :=
  let p:=certificate M g
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenConvexSupport.paid M g p.1 p.2
noncomputable section
theorem sound : DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.ValidGate passes:=by
  intro M g ok
  exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenConvexSupport.lower M g _ _ ok

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "R" => Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (id : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (bank : Fin 4) :
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.blocksWith passes c R bank=false:=
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.original_using M T hb passes sound hm c id bank
end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenTension
