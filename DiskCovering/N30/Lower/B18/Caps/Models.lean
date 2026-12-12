module

public import DiskCovering.N30.Lower.B18.Caps.RodPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels
open DiskCovering.Geometry.Basic (length)

/-- The first fan has three rim edges. A signed double entry picks the endpoint
from which the original quadrilateral cap is triangulated. -/
structure Center where
  word : List Int
  zero : Nat
  reverse : Bool
  deriving Inhabited, DecidableEq

def base (c : Center) (i : Nat) := ((c.word.take i).map (fun k=>1+k.natAbs)).sum
def rim (c : Center) (v : Nat) :=
  36+(if c.reverse then c.zero+10-v%10 else v+10-c.zero)%10

def centerRows (c : Center) : List (List Nat) :=
  let atRim:=fun i=>rim c (base c i)
  let spoke:=(List.range c.word.length).map
    (fun i=>[if i<3 then 46 else 47,atRim i,atRim (i+1)])
  let caps:=(List.range c.word.length).flatMap fun i=>
    let k:=c.word.getD i 0
    let s:=base c i
    let v:=fun j=>rim c (s+j)
    if k=0 then []
    else if k.natAbs=1 then [[v 0,v 1,v 2]]
    else if 0<k then [[v 0,v 1,v 2],[v 0,v 2,v 3]]
    else [[v 3,v 2,v 1],[v 3,v 1,v 0]]
  spoke ++ [[46,47,atRim 0],[47,46,atRim 3]] ++ caps

structure Cut where
  steps : List Nat
  ear : Nat
  offset : Nat

def siteOwner (j : Nat) := 18+j%18
def count (w : Cut) (i : Nat) := (w.steps.take i).sum
def start (w : Cut) := count w w.ear+w.offset
def receiver (w : Cut) (j : Nat) :=
  ((List.range 10).find? (fun i=>decide (j<count w (i+1)))).getD 0

/-- The owner coordinate is zero at the first of the two original edges of
the ear. The two special rows use the OOO and cut SOO face in this order. -/
def outerRows (w : Cut) : List (List Nat) :=
  let outer := (List.range 18).map fun r=>
    let i:=receiver w ((start w+r)%18)
    if r=0 then [18,19,20] else if r=1 then [36+i,18,20]
    else [36+i,siteOwner r,siteOwner (r+1)]
  let belt := (List.range 10).map fun i=>
    [36+i,siteOwner (count w (i+1)+18-start w),36+(i+1)%10]
  outer ++ belt

def faces (c : Center) (w : Cut) := outerRows w ++ centerRows c

def balanced (ear : Fin 9) : Cut := ⟨0::List.replicate 9 2,ear.val+1,0⟩

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels
