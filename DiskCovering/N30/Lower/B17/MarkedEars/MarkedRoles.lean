module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedRoles
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks
open scoped Fin.NatCast

abbrev Names := Std.HashMap (List Nat) Nat
abbrev Fees := Std.HashMap (Nat × Nat) (Nat × Nat)
def nameList (p : Payload) := parse p (readList (readList readNat))
def valueList (p : Payload) := parse p (readList (readMany readNat 4))

def block {α : Type} (read : Payload→Option (List α)) (p : Payload) (h : (read p).isSome=true) : DecodedBlock read:=
  ⟨p,(read p).getD [],rfl,h⟩

def names (blocks : List (DecodedBlock nameList)) : Names :=
  Std.HashMap.ofList (((blocks.flatMap DecodedBlock.rows).zipIdx).map fun (vs,i)=>(vs,i+1))

def fees (blocks : List (DecodedBlock valueList)) : Fees :=
  Std.HashMap.ofList ((blocks.flatMap DecodedBlock.rows).map fun r=>
    ((r.getD 0 0,r.getD 1 0),(r.getD 2 0,r.getD 3 0)))

def adjacency (edges : List Wire) : Array (List Nat) :=
  edges.foldl (init:=Array.replicate 88 []) fun a (i,j)=>
    (a.modify i (j::·)).modify j (i::·)

def base (adj : Array (List Nat)) : Array Nat :=
  (List.range 88).toArray.map fun i=>
    if i<17 then 0 else if i<34 then 1 else if i<45 then 2 else if i<47 then 3
    else if i<58 then 4 else if i<75 then
      if (adj.getD i []).all (fun v=>decide (17≤v ∧ v<34)) then 9 else 5
    else 6+((adj.getD i []).filter (fun v=>decide (45≤v ∧ v<47))).length

def refineColors (adj : Array (List Nat)) (key : Names) (ids : Array Nat) : Array Nat :=
  (List.range 88).toArray.map fun i=>
    let neighbors:=((adj.getD i []).map fun j=>ids.getD j 0).mergeSort
    key.getD (ids.getD i 0::neighbors) 0

def lookup (ids : Array Nat) (p : Fees) (e : Wire) :=
  let a:=ids.getD e.1 0
  let b:=ids.getD e.2 0
  p.getD (min a b,max a b) (0,0)

def mix (old prior : Nat) (quote : Nat × Nat) : Nat :=
  (quote.2*quote.1+prior*old)/(quote.2+prior)

structure Book where
  first : Names
  second : Names
  initial : Fees
  radiusOne : Fees
  radiusTwo : Fees

def tariffs (book : Book) (edges : List Wire) : Array Nat :=
  let adj:=adjacency edges
  let z:=base adj
  let z1:=refineColors adj book.first z
  let z2:=refineColors adj book.second z1
  edges.toArray.map fun e=>
    let a:=(lookup z book.initial e).1
    let b:=mix a 1 (lookup z1 book.radiusOne e)
    let c:=mix b 4 (lookup z2 book.radiusTwo e)
    max 1 ((c*2048+50000)/100000)

def group (adj : Array (List Nat)) (w : Rings.RingMesh.Code 11) (e : Wire) : Nat :=
  let i:=max e.1 e.2
  if i<47 then 0 else if i<58 then 1 else if i<75 then
    match (adj.getD i []).find? (fun v=>decide (34≤v ∧ v<45)) with
    | none=>2
    | some j=>2+Rings.RingMesh.advance w ((j-34:Nat):Fin 11)
  else 6+((adj.getD i []).filter (fun v=>decide (45≤v ∧ v<47))).length

/-- All final rod prices are integers on the common 1/1024 grid. -/
def weighted (book : Book) (w : Rings.RingMesh.Code 11) (fs : List Triangle)
    (den : Nat) (multipliers : Array Nat) : Array Nat :=
  let edges:=rods w fs
  let adj:=adjacency edges
  (edges.toArray.zip (tariffs book edges)).map fun (e,p)=>
    let n:=p*multipliers.getD (group adj w e) den
    (2*n*1024+2048*den)/(2*2048*den)

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedRoles
