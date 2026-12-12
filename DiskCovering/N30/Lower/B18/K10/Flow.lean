module

public import DiskCovering.N30.Lower.B18.Planar.Phases.Rods

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFlow
open Planar.Phases.B18Actual.PhaseBounds Four.B18Actual.FourPrice

structure State where
  (supply potential sent : Array Int)

def entry (v : Array Int) (i j : Nat) := v.getD (18*i+j) 0
def cost (M : Matrix) (i j : Nat) := val M (Fin.ofNat 18 i) (Fin.ofNat 18 j)
def unknown : Int := 10^12

/-- A shortest augmenting path is only a proposal. The price checker later
uses each signed flow on its own two true endpoints and permits any residual
imbalance through the eighteen gap upper bounds. -/
def augment (M : Matrix) (s : State) (source : Nat) : Option State:=do
  let mut dist := (Array.replicate 18 unknown).set! source 0
  let mut pending := dist
  let mut prior := Array.replicate 18 18
  let mut sink := 18
  for _ in [:18] do
    let mut node := 18
    let mut best := unknown
    for i in [:18] do
      let fee:=pending.getD i unknown
      if fee<best then
        node:=i
        best:=fee
    if node=18 then return ←none
    pending:=pending.set! node (unknown+1)
    if s.supply.getD node 0<0 then
      sink:=node
      break
    for j in [:18] do
      let previous:=pending.getD j (unknown+1)
      if previous≤unknown then
        let reduced:=if entry s.sent j node>0 then 0 else cost M node j+s.potential.getD node 0-s.potential.getD j 0
        let v:=best+reduced
        if v<previous then
          dist:=dist.set! j v
          pending:=pending.set! j v
          prior:=prior.set! j node
  if sink=18 then return ←none
  let mut j:=sink
  let mut volume:=min (s.supply.getD source 0) (-(s.supply.getD sink 0))
  let mut path : List (Nat×Nat):=[]
  for _ in [:18] do
    if j=source then break
    let i:=prior.getD j 18
    if i=18 then return ←none
    let rev:=entry s.sent j i
    if 0<rev then volume:=min volume rev
    path:=(i,j)::path
    j:=i
  if j≠source ∨ volume≤0 then return ←none
  let sent:=path.foldl (fun (f : Array Int) (a,b)=>
    let old:=entry f b a
    if old>0 then f.set! (18*b+a) (old-volume) else f.set! (18*a+b) (entry f a b+volume)) s.sent
  let supply:=(s.supply.set! source (s.supply.getD source 0-volume)).set! sink (s.supply.getD sink 0+volume)
  let potential:=Array.ofFn (fun i : Fin 18=>s.potential.getD i.val 0+min (dist.getD sink unknown) (dist.getD i.val unknown))
  return ⟨supply,potential,sent⟩

def search (M : Matrix) : Nat→State→State
  | 0,s=>s
  | n+1,s=>match (List.range 18).find? (fun i=>decide (0<s.supply.getD i 0)) with
    | none=>s
    | some source=>match augment M s source with
      | none=>s
      | some out=>search M n out

def solve (M : Matrix) (balance : Array Int) : Array Int×Array Int:=
  let s:=search M 151 ⟨balance,Array.ofFn (fun j:Fin 18=>val M 0 j),Array.replicate 324 0⟩
  let u:=Array.ofFn (fun a : Chord=>
    let i:=(Four.B18Actual.FourCircle.src a.val).val
    let j:=(Four.B18Actual.FourCircle.dst a.val).val
    entry s.sent i j-entry s.sent j i)
  (u,s.potential.map (fun j=>j-s.potential.getD 0 0))
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFlow
