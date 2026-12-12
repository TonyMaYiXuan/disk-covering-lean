module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
open Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def digits (length total : ℕ) : List (List ℕ) :=
  match length with
  | 0 => if total=0 then [[]] else []
  | n+1 => (List.range (min 4 total+1)).flatMap (fun d=>(digits n (total-d)).map (d::·))

def role (k : ℕ) : List ℕ := if k=0 then [0,2,0] else if k=1 then [1,2,0] else [0,3,0]
def own (j : ℕ) := 17+j%17
def codes (base : ℕ) (v : List ℕ) := v.foldl (fun a b=>base*a+b) 0
def count (a : ℕ) (v : List ℕ) := (v.filter (·==a)).length

def masks (k : ℕ) (w : List ℕ) : List (List ℕ) :=
  let zeros:=List.replicate w.length 0
  let th:=count 3 w
  let fo:=count 4 w
  let free:=if (fo=0 ∧ th≤([2,1,1,0]:List ℕ).getD k 0) ∨ (k=0 ∧ fo=1 ∧ th=0) then [zeros] else []
  let marked:=if k=0 ∧ fo=0 then w.zipIdx.flatMap (fun (g,i)=>
    if g=2 ∧ th=0 then [zeros.set i 1] else if g=3 ∧ th=1 then [zeros.set i 1,zeros.set i 2] else [])
    else []
  free++marked

structure Word where
  body : List ℕ
  ears : List ℕ
  deriving DecidableEq,Inhabited

def reflected (w : Word) : Word :=
  ⟨w.body.reverse,(w.body.zip w.ears).reverse.map fun (g,m)=>
    if g=3 ∧ m=1 then 2 else if g=3 ∧ m=2 then 1 else m⟩

def ordinal (w : Word) := codes 5 w.body * 4^w.body.length+codes 4 w.ears

def words (K k : ℕ) : List Word :=
  (digits (K-1) (17-(role k).sum)).flatMap (fun b=>
    ((masks k b).map (Word.mk b)).filter (fun w=>
      decide (k≠0 ∧ k≠2 ∨ ordinal w≤ordinal (reflected w))))

def shell (K i : ℕ) :=
  match i%(K+2) with
  | 0 => 34
  | 1 => 34+K
  | i+2 => 34+i

def fan (s start span mask : ℕ) : List Triangle :=
  (List.range span).map (fun d=>
    let j:=start+d
    if mask.testBit d then (own j,own (j+1),own (j+2))
    else if 0<d ∧ mask.testBit (d-1) then (own (j-1),own (j+1),s)
    else (own j,own (j+1),s))

def rawExterior (K : ℕ) (roles : List ℕ) (leafMask : ℕ) (w : Word) : List Triangle :=
  let widths:=roles++w.body
  let cuts:=[0,leafMask,0]++w.ears
  let first:=widths.zipIdx.flatMap (fun (span,i)=>
    fan (shell K i) (widths.take i).sum span (cuts.getD i 0))
  let rim:=widths.zipIdx.map (fun (_,i)=>(shell K i,own (widths.take (i+1)).sum,shell K (i+1)))
  first++rim

def exterior (K k : ℕ) (w : Word) : List Triangle :=
  rawExterior K (role k) (if k=3 then 1 else 0) w

def ringSource (K k : ℕ) (word : Word) : Source :=
  ⟨35+K,exterior K k word,(List.range K).map (34+·),false,22-K⟩

/-- Orient triangles and put their smallest physical label first before assigning witnesses. -/
def normalize (t : Triangle) : Triangle :=
  let (a,b,c):=t
  if a≤b ∧ a≤c then (a,b,c) else if b≤c then (b,c,a) else (c,a,b)
def key (t : Triangle) := 144*t.1+12*t.2.1+t.2.2

def collar (phase : ℕ) : List Triangle :=
  let d:=if phase=2 then [9,11,10] else [9,10,11]
  let offset:=(phase+1)%3
  let paint:=fun i : ℕ=>d.getD (((i+offset)/3)%3) 0
  let shellFaces:=(List.range 9).map fun i=>(i,(i+1)%9,paint i)
  let switches:=(List.range 9).filterMap fun i=>
    let before:=paint ((i+8)%9)
    let after:=paint i
    if before=after then none else some (i,after,before)
  let deep:Triangle:=(d.getD 0 0,d.getD 1 0,d.getD 2 0)
  ((shellFaces++switches++[deep]).map normalize).mergeSort (fun a b=>decide (key a≤key b))

structure Tail where
  family : ℕ
  fans : List (ℕ×ℕ×ℕ)
  deriving Inhabited

/-- The third coordinate is the ear-bit mask within the selected fan. -/
def tails : List Tail := [
  ⟨0,[(2,3,0),(5,3,0),(8,3,0)]⟩, ⟨1,[(3,3,0),(6,3,0)]⟩, ⟨1,[(3,3,0),(14,3,0)]⟩,
  ⟨1,[(11,3,0),(14,3,0)]⟩, ⟨2,[(3,3,0),(6,3,0)]⟩, ⟨2,[(3,3,0),(14,3,0)]⟩,
  ⟨0,[(2,2,1),(4,3,0)]⟩, ⟨0,[(12,2,1),(14,3,0)]⟩, ⟨1,[(3,2,1)]⟩, ⟨1,[(15,2,1)]⟩,
  ⟨2,[(3,2,1)]⟩, ⟨2,[(5,2,1)]⟩, ⟨2,[(6,2,1)]⟩, ⟨2,[(7,2,1)]⟩, ⟨2,[(8,2,1)]⟩,
  ⟨2,[(9,2,1)]⟩, ⟨3,[(14,3,0)]⟩]

def choose : ℕ→List ℕ→List (List ℕ)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,i::rest => (choose k rest).map (i::·)++choose (k+1) rest

def coreLabel (v : ℕ) := 34+v+(if 9≤v then 1 else 0)
def coreTriangle (t : Triangle) : Triangle := (coreLabel t.1,coreLabel t.2.1,coreLabel t.2.2)

def shortOuter (t : Tail) (mark : List ℕ) : List Triangle :=
  let w:=role t.family
  let leaf:=w.zipIdx.flatMap (fun (span,i)=>
    let start:=(w.take i).sum
    let s:=shell 9 i
    fan s start span (if i=1 ∧ t.family=3 then 1 else 0) ++
      (if i<2 then [(s,own (start+span),shell 9 (i+1))] else []))
  let flank : List Triangle := [(42,own 0,34),(34,own w.sum,35)]
  let blocks:=(mark.zip t.fans).flatMap (fun (j,start,span,m)=>fan (34+j) start span m)
  leaf++flank++blocks

def shortSource (t : Tail) (phase : ℕ) (mark : List ℕ) : Source :=
  let selected:=(collar phase).map coreTriangle++shortOuter t mark
  ⟨47,selected,(List.range 17).map (17+·),true,41-selected.length⟩

def shortSources (i : ℕ) : List Source :=
  let T:=tails.getD i default
  (List.range 3).flatMap (fun ph=>(choose T.fans.length ((List.range 8).map (1+·))).map
    (shortSource T ph))


abbrev ReaderCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def readScaledPriceCS : ReaderCS Price := do
  let sc ← Exact.Certificate.CompactStream.readNat
  if sc == 0 then fun _ => none else
  let w ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat
  let d ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readInt
  let a ← Exact.Certificate.CompactStream.readNat
  let z : ℤ := (sc : ℤ)
  return ⟨w, d.map (· * z), a * sc⟩

def decodeScaledPricesCS (p : Exact.Certificate.CompactStream.Payload) : Array Price :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readScaledPriceCS)).getD [] |>.toArray

def decodeIdsCS (p : Exact.Certificate.CompactStream.Payload) : List ℕ :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat)).getD []

end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
