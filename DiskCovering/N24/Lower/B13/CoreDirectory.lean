module

public import DiskCovering.N24.Lower.Exact.SortedArraySearch
public import DiskCovering.N24.Lower.B13.CoreBounds
public import DiskCovering.N24.Lower.B13.CoreData
public import Init.Data.Array.BinSearch

@[expose] public section

namespace DiskCovering.N24.Lower.B13.CoreDirectory
open DiskCovering.N24.Lower.B13.CoreExtension
open scoped BigOperators

def vertices (f : Face (Fin 11)) := f.image Prod.fst

/-- The ranking only selects a candidate. The checker subsequently compares
all eleven actual unordered triangles, so no hash injectivity is needed. -/
def rank (f : Face (Fin 11)) : ℕ :=
  let s:=vertices f
  let high:=s.sup Fin.val
  let low:=10-s.sup (fun v=>10-v.val)
  let middle:=(∑ v∈s,v.val)-high-low
  low+middle.choose 2+high.choose 3

def key (P : Family (Fin 11)) := ∑ f∈P,2^(rank f)

def act (code : Fin 36) (v : Fin 11) : Fin 11 :=
  let flip:=code.val/18
  let shift:=(code.val/2)%9
  if h : v.val<9 then
    ⟨(shift+(if flip=0 then v.val else 9-v.val))%9,by omega⟩
  else if code.val%2=0 then v else ⟨19-v.val,by have:=v.isLt; omega⟩

def pattern (i : Fin 52) (a : Fin 36) : Finset (Finset (Fin 11)) :=
  (Finset.univ : Finset (Fin 11)).image (fun j=>
    ((Finset.univ : Finset (Fin 11)).filter (fun v=>
      (DiskCovering.N24.Lower.B13.CoreData.patterns.getD (i.val*11+j.val) 0).toNat.testBit v.val)).image (act a))

def route (k : Fin 1728) := (DiskCovering.N24.Lower.B13.CoreData.routing.getD k.val 0).toNat
def shapeAt (k : Fin 1728) := pattern ⟨route k/36%52,Nat.mod_lt _ (by decide)⟩
  ⟨route k%36,Nat.mod_lt _ (by decide)⟩

def matchRow (P : Family (Fin 11)) (row : ℤ) : Bool :=
  let k:=row.toNat%4096
  if hk : k<1728 then decide (P.image vertices=shapeAt ⟨k,hk⟩) else false

def lookup (P : Family (Fin 11)) : Bool :=
  match DiskCovering.N24.Lower.Exact.SortedArraySearch.search DiskCovering.N24.Lower.B13.CoreData.directory (Int.ofNat (4096*key P))
      (fun x y=>decide (x.toNat/4096 < y.toNat/4096)) with
  | none => false
  | some row => matchRow P row

theorem lookup_index {P : Family (Fin 11)} (h : lookup P=true) :
    ∃ k : Fin 1728,P.image vertices=shapeAt k := by
  unfold lookup at h
  split at h
  · contradiction
  · unfold matchRow at h
    dsimp only at h
    split at h
    · exact ⟨_,of_decide_eq_true h⟩
    · contradiction

theorem lookup_sound {P : Family (Fin 11)} (h : lookup P=true) :
    ∃ i : Fin 52,∃ a : Fin 36,P.image vertices=pattern i a := by
  obtain ⟨k,hk⟩:=lookup_index h
  exact ⟨_,_,hk⟩
end DiskCovering.N24.Lower.B13.CoreDirectory
