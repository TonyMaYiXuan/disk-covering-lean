module

public import DiskCovering.N24.Lower.B15.Rings.PhysicalFootprints
public import DiskCovering.N24.Lower.B15.Rings.Transport
public import DiskCovering.N24.Lower.B15.Rings.ProfileDomain

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Layout
open DiskCovering.Geometry.Basic (length)
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B15.Rings.OriginalMesh DiskCovering.N24.Lower.B15.Rings.Footprints

def strip (p ear : ℕ) (i : Fin 8) := (List.range (tDigit p i.val)).map
  (fun j=>if ear=1+4*i.val+j then 2 else 1)

def placements (p : ℕ) :=
  let index:=List.finRange 8
  let nonzero:=index.filter (fun j=>0<earDigit p j.val)
  match nonzero with
  | [] => [0]
  | [i] => (List.range (tDigit p i.val)).map (fun j=>1+4*i.val+j)
  | _ => []

def packSteps (p : ℕ) := (List.finRange 8).map (fun j=>tDigit p j.val+earDigit p j.val)
def guardCount (p : ℕ) := ((packSteps p).filter (0<·)).length

structure LayoutRow where
  core : Fin 39
  profile : ℕ
  head : ℕ
  declarations : List ℕ
  deriving Inhabited

structure Outlet where
  tag : ℕ
  index : ℕ
  move : Move
  a : Feature
  b : Option Feature
  deriving Inhabited

def readRow : Reader LayoutRow := fun c=>do
  let (g,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 39 c
  let (p,c) ← readNat c
  let (h,c) ← readNat c
  let (v,c) ← readList readNat c
  return (⟨g,p,h,v⟩,c)

def readOutlet : Reader Outlet := fun c=>do
  let (t,c) ← readNat c
  let (i,c) ← readNat c
  let (r,c) ← readNat c
  let (v,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 15 c
  let (s,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 8 c
  let (k,c) ← readNat c
  let (a,c) ← readNat c
  let (l,c) ← readNat c
  let (b,c) ← readNat c
  if r≤1 then return (⟨t,i,⟨r==1,v,s⟩,⟨k,a⟩,if l=3 then none else some ⟨l,b⟩⟩,c) else none

def strideWord (a : Fin 16) (p : ℕ) :=
  digits 5 (moved a (fun j=>tDigit p j.val+earDigit p j.val))

def early (strides : Array ℕ) (r : LayoutRow) : Bool :=
  let k:=guardCount r.profile
  if r.head=1 then decide (k=6)
  else if r.head=2 then decide (r.core.val∈([16,17,18,19,20,23,25]:List ℕ) ∧ (k=7 ∨ k=8))
  else if r.head=3 then decide (r.core.val∈([26,31,32,33,35]:List ℕ) ∧ k=8)
  else
    let a : Fin 16:=⟨(r.head-4)%16,Nat.mod_lt _ (by decide)⟩
    let index:=(r.head-4)/16
    preserves r.core a && decide (strides[index]? = some (r.core.val*390625+strideWord a r.profile))

def outletOK (fs : List ℕ) (W : Fans) (t : Outlet) :=
  if t.tag=0 then DiskCovering.N24.Lower.B15.Rings.Footprints.quota W fs t.a t.b
  else if h : t.index<2463 then transfers fs (DiskCovering.N24.Lower.B15.Rings.Targets.index ⟨_,h⟩).faces t.move else false

def check (outlets : Array Outlet) (strides : Array ℕ) (r : LayoutRow) : Bool :=
  if 0<r.head then early strides r
  else
    let choices:=placements r.profile
    decide ((∑ j : Fin 8,earDigit r.profile j.val)≤1 ∧
      0<choices.length ∧ choices.length=r.declarations.length) &&
    (choices.zip r.declarations).all fun (ear,k)=>
      let W:=strip r.profile ear
      (outlets[k]?).any (outletOK (codes r.core W) W)

end DiskCovering.N24.Lower.B15.Rings.Layout
