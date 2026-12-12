module

public import DiskCovering.N29.Lower.B17.Central.CatalogData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods
open scoped Classical

/-- Original relative cumulative coordinates. The left endpoint may be
negative in the one-ear branch. -/
structure Word where
  shape : Fin 471
  single : Bool
  ear : Fin 10
  cuts : Array Int
  deriving DecidableEq,Inhabited

def read (w : Word) (i : Nat) := w.cuts[i]?.getD 0
def site (v : Nat) : Fin 29 := ⟨v%29,by omega⟩
def ownerAtCut (c : Int) := site ((c%17).toNat)
def shellAt (s : Nat) := site (17+s%10)
def turnAt (w : Word) (j : Nat) :=
  (List.range 10).find? fun t=>
    let m:=(read w t-(j:Int)+16)/17
    let x:=(j:Int)+17*m
    decide (read w t≤x ∧ x<read w (t+1))

def row (w : Word) (j : Fin 39) : Finset (Fin 29) :=
  let i:=j.val
  if i<17 then
    if w.single && decide (i=0) then {site 0,site 1,site 2}
    else if w.single && decide (i=1) then {shellAt w.ear.val,site 0,site 2}
    else {site i,site ((i+1)%17),shellAt (w.ear.val+(turnAt w i).getD 0)}
  else if i<27 then
    let s:=i-17
    let t:=(s+10-w.ear.val)%10
    {shellAt s,shellAt (s+1),ownerAtCut (read w (if w.single then (t+1)%10 else t+1))}
  else
    let code:=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.patterns[w.shape.val]?.getD 0
    let f:=(DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.triples[DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.numberAt code (i-27)]?).getD ∅
    f.image fun u=>site (17+u.val)

def anchors : Finset (Nat × Nat) :=
  (Finset.range 17).biUnion fun i=>{(i,17+i),(i,17+(i+1)%17)}

def rods (fs : Fin 39→Finset (Fin 29)) : Finset (Nat × Nat) :=
  anchors ∪ Finset.univ.biUnion (fun j=>(fs j).image (fun u=>(46+j.val,17+u.val)))

/-- Read a literal returned by the physical source. Edges are packed as
two unsigned bytes; every original endpoint is less than 85. -/
def unpack (rows : Array Nat) : Finset (Nat × Nat) :=
  rows.toList.toFinset.image (fun code=>(code/256,code%256))

end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods
