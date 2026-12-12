module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources
open Geometry.Basic (length)
open K9.LeafNineWords K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords

/-- Extend only the actual width-three marked receiver, or the marked pair of
consecutive shell transfers. Unmarked slots between them have capacity three. -/
def extensions (a span mask : ℕ) : List (ℕ×ℕ):=
  if mask=0 then [(a,span)] else [(a,2),(a,3),(a-1,3)]

def room (lastSlot lastOwner : ℕ) : List (ℕ×(ℕ×ℕ×ℕ))→Bool
  | []=>decide (lastSlot≤9 ∧ lastOwner≤17 ∧ 17-lastOwner≤3*(9-lastSlot))
  | (slot,start,span,mask)::rest=>
    (extensions start span mask).any (fun (v,n)=>
      decide (lastSlot<slot ∧ lastOwner≤v ∧ v-lastOwner≤3*(slot-lastSlot-1)) &&
        room slot (v+n) rest)

def fits (t : Tail) (marks : List ℕ) := room 0 (role t.family).sum (marks.zip t.fans)

def permitted (i : ℕ) : List Source:=
  let t:=tails.getD i default
  let marks:=(choose t.fans.length ((List.range 9).map (1+·))).filter (fits t)
  models.flatMap (fun F=>marks.map (restored t F))

theorem contains {i : Fin 17} {F : Faces} {marks : List ℕ}
    (core : F∈models) (bound : marks∈choose (tails.getD i.val default).fans.length ((List.range 9).map (1+·)))
    (capacity : fits (tails.getD i.val default) marks=true) :
    restored (tails.getD i.val default) F marks∈permitted i.val:=
  List.mem_flatMap.mpr ⟨F,core,List.mem_map.mpr ⟨marks,List.mem_filter.mpr ⟨bound,capacity⟩,rfl⟩⟩

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources
