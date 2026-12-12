module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
public import Std.Data.HashMap.Basic
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenContours
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph Fin.NatCast

abbrev Face := Nat × Nat × Nat
abbrev Frame := Fin 120

/-- The cap list is read around the bare cycle. Its entries are 0 (no cap),
1 (one triangle), 2 or 3 (two triangles with the indicated diagonal).
A triangle has three successive deep fans. A path has fan colors 0,1,2,1. -/
structure Seed where
  triangle : Bool
  a : Nat
  b : Nat
  c : Nat
  caps : List Nat
  deriving Inhabited

def choose : Nat → List Nat → List (List Nat)
  | 0,_=>[[]]
  | _+1,[]=>[]
  | k+1,x::xs=>(choose k xs).map (x::·) ++ choose (k+1) xs

def capWords (k u : Nat) : List (List Nat) := Id.run do
  let mut out := #[]
  for c2 in [0,1] do
    let c1:=u-2*c2
    if 2*c2≤u && c1+c2≤k then
      for q in choose c2 (List.range k) do
        for ordinary in choose c1 ((List.range k).filter fun i=> !(q.contains i)) do
          for hand in (if c2=0 then [2] else [2,3]) do
            out:=out.push ((List.range k).map fun i=>
              if q.contains i then hand else if ordinary.contains i then 1 else 0)
  return out.toList

def forSize (u : Nat) : List Seed := Id.run do
  let k:=10-u
  let ws:=capWords k u
  let mut out:= #[]
  for a in [1:7] do
    for b in [a:7] do
      let c:=k-a-b
      if a+b+c=k && b≤c && c≤6 && !(a=1 && b=1) then
        for w in ws do out:=out.push ⟨true,a,b,c,w⟩
  for a in [2:8] do
    for c in [a:8] do
      let rem:=k-a-c
      if a+c≤k && rem≤5 && !(rem=0 && (a=2 || c=2)) then
        for b in [0:rem/2+1] do
          for w in ws do out:=out.push ⟨false,a,b,c,w⟩
  return out.toList

def advance (w : Nat) : Nat := if w=0 then 1 else if w=1 then 2 else 3

def faces (s : Seed) : List Face := Id.run do
  let cp:=(s.caps.map advance).scanl (·+·) 0
  let k:=s.caps.length
  let atShell (j : Nat) := (cp.getD (j%k) 0)%10
  let mut fs : Array Face := if s.triangle then
    #[(10,11,12),(10,11,atShell s.a),(11,12,atShell (s.a+s.b)),(12,10,atShell 0)]
    else #[(10,11,atShell 0),(10,11,atShell s.a),(11,12,atShell (s.a+s.b)),
           (11,12,atShell (s.a+s.b+s.c))]
  for e in [0:k] do
    let p:=atShell e
    let v:=atShell (e+1)
    let d:=if e<s.a then 10 else if e<s.a+s.b then 11 else if s.triangle || e<s.a+s.b+s.c then 12 else 11
    fs:=fs.push (d,p,v)
    let a:=(p+1)%10
    let b:=(p+2)%10
    match s.caps.getD e 0 with
    | 1=>fs:=fs.push (p,a,v)
    | 2=>fs:=(fs.push (p,a,v)).push (a,b,v)
    | 3=>fs:=(fs.push (p,b,v)).push (p,a,b)
    | _=>pure ()
  return fs.toList

def index (p : Frame) (v : Nat) : Nat :=
  if v<10 then
    let j:=p.val/12
    if p.val/6%2=0 then (j+v)%10 else (j+10-v)%10
  else
    let j:=p.val%6/2
    if p.val%2=0 then 10+(j+v-10)%3 else 10+(j+13-v)%3

def numeric (a b c : Nat) : Nat :=
  let lo:=min a (min b c)
  let hi:=max a (max b c)
  (lo*13+(a+b+c-lo-hi))*13+hi

def images (fs : List Face) (p : Frame) : List Nat :=
  (fs.map fun f=>numeric (index p f.1) (index p f.2.1) (index p f.2.2)).mergeSort

def rank (fs : List Nat) : Nat := fs.foldl (fun acc n=>acc*2197+n) 0

/-- Every word has exactly fourteen rows. Base 2197 compares the sorted
three-site rows in their original lexicographic order. -/
def normal (s : Seed) : Nat :=
  let fs:=faces s
  let keys:=(List.finRange 120).filterMap fun p=>
    if s.triangle || index p 11=11 then some (rank (images fs p)) else none
  keys.foldl min (2197^14)

def catalog : Array Seed := Id.run do
  let all:=(List.range 6).flatMap forSize
  let mut seen : Std.HashMap (Bool × Nat) Seed := {}
  for s in all do
    let k:=(s.triangle,normal s)
    if !seen.contains k then seen:=seen.insert k s
  let sorted:=seen.toList.mergeSort fun a b=>
    if a.1.1=b.1.1 then decide (a.1.2≤b.1.2) else !a.1.1
  return (sorted.map Prod.snd).toArray

def seed (i : Fin 1976) : Seed := catalog[i.val]?.getD default

def site (v : Nat) : Vertex := if v<10 then .inl (v:Rim) else .inr ((v-10:Nat):Deep)

def named (p : Frame) (f : Face) : Finset Vertex :=
  {site (index p f.1),site (index p f.2.1),site (index p f.2.2)}

def rows (i : Fin 1976) (p : Frame) := ((faces (seed i)).map (named p)).toFinset

def fromRows (fs : Finset (Finset Vertex)) : Graph :=
  let edge (a b : Vertex) := fs.checkAny fun f=>decide (a∈f ∧ b∈f ∧ a≠b)
  let s (d : Deep):=Finset.univ.filter fun i : Rim=>edge (.inl i) (.inr d)=true
  ⟨Finset.univ.filter (fun c=>edge (.inl (ends c).1) (.inl (ends c).2)),s 0,s 1,s 2,
    (((if edge (.inr 0) (.inr 1) then 1 else 0)+(if edge (.inr 0) (.inr 2) then 2 else 0)+
      (if edge (.inr 1) (.inr 2) then 4 else 0):ℕ):LowEdges)⟩

def placed (i : Fin 1976) (p : Frame) : Graph := fromRows (rows i p)

set_option maxRecDepth 4000 in
theorem count : catalog.size=1976 ∧ (catalog.filter (fun s=>s.triangle)).size=602 := by native_decide

end DiskCovering.N30.Lower.B17.Whole.Ten.TenContours
