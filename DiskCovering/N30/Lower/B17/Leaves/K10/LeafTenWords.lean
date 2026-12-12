module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords
open Geometry.Basic (length)
open K9.LeafNineTariff K9.LeafNineWords

abbrev Faces := List Triangle

def ordered (rows : Faces) : Faces :=
  (rows.map normalize).mergeSort fun a b=>decide (key a≤key b)

def lex : List ℕ→List ℕ→Bool
  | [],_=>true
  | _::_,[]=>false
  | a::ss,b::ts=>if a=b then lex ss ts else decide (a<b)

def lesser (a b : Faces) : Bool:=lex (a.map key) (b.map key)

/-- The original ten-shell disk with two adjacent degree-six deep sites has
eight deep-neighbor shell sites. Two omitted shell sites lie in separate
one-face caps or in one quadrilateral. Both diagonals are represented. -/
def model (a b phase : ℕ) (back : Bool) : Faces :=
  let base:=(List.range 10).filter (fun v => v != a && v != b)
  let sh:=fun j : ℕ=>base.getD (j%8) 0
  let deep:=fun j : ℕ=>if (j+phase)%8<4 then 10 else 11
  let edge:=(List.range 8).flatMap fun j=>
    let u:=sh j
    let v:=sh (j+1)
    let n:=(u+1)%10
    let z:=(u+2)%10
    let caps:Faces:=if n=v then [] else if z=v then [(u,n,v)]
      else if back then [(u,n,v),(n,z,v)] else [(u,n,z),(u,z,v)]
    [(u,v,deep j)]++(if deep j=deep (j+1) then [] else [(v,deep (j+1),deep j)])++caps
  let swap:=fun j : ℕ=>if j=10 then 11 else if j=11 then 10 else j
  let l:=ordered edge
  let r:=ordered (edge.map (fun t=>(swap t.1,swap t.2.1,swap t.2.2)))
  if lesser l r then l else r

def models : List Faces :=
  ((List.range 10).flatMap (fun a=>(List.range 10).flatMap fun b=>
    if a<b then (List.range 4).flatMap (fun phase=>
      (if (a+1)%10=b ∨ (b+1)%10=a then [false,true] else [false]).map (model a b phase)) else [])).mergeSort lesser

def center (v : ℕ) := 34+v+(if 10≤v then 1 else 0)
def centerRow (t : Triangle) : Triangle := (center t.1,center t.2.1,center t.2.2)

def outside (t : Tail) (marks : List ℕ) : Faces :=
  let w:=role t.family
  let leaf:=w.zipIdx.flatMap (fun (span,i)=>
    let start:=(w.take i).sum
    let s:=K9.LeafNineWords.shell 10 i
    fan s start span (if i=1 ∧ t.family=3 then 1 else 0) ++
      (if i<2 then [(s,own (start+span),K9.LeafNineWords.shell 10 (i+1))] else []))
  let flank:Faces:=[(43,own 0,34),(34,own w.sum,35)]
  let blocks:=(marks.zip t.fans).flatMap (fun (j,start,span,m)=>fan (34+j) start span m)
  leaf++flank++blocks

def restored (t : Tail) (core : Faces) (marks : List ℕ) : Source :=
  let fs:=core.map centerRow++outside t marks
  ⟨47,fs,(List.range 17).map (17+·),true,41-fs.length⟩

def short (tail : ℕ) : List Source :=
  let t:=tails.getD tail default
  models.flatMap fun rows=>(choose t.fans.length ((List.range 9).map (1+·))).map (restored t rows)

def rings (k : ℕ) := (words 10 k).map (ringSource 10 k)

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords
