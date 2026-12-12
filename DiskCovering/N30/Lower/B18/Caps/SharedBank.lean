module

public import DiskCovering.N30.Lower.B18.Caps.Bank
public import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block000
public import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block001
public import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block002
public import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block003
public import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block004
meta import DiskCovering.N30.Lower.B18.Caps.Decode
meta import DiskCovering.N30.Lower.B18.Caps.Bank
meta import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block000
meta import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block001
meta import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block002
meta import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block003
meta import DiskCovering.N30.Lower.B18.Caps.SharedBank.Block004

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll
open SharedBank.B18Actual.CapAll (checked0 checked1 checked2 checked3 checked4)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice

def sources : List DiskCovering.N30.Lower.B18.Caps.B18Actual.CapDecode.Block := [PriceBank.B18Actual.CapBank.block0, PriceBank.B18Actual.CapBank.block1, checked0, checked1, checked2, checked3, checked4]

def catalog := Exact.Certificate.IndexedBlocks.flattenCheckedLists accepts sources

theorem count : catalog.val.length=4327:=by native_decide

def pick (fs : List (List Nat)) : List Packet → Option Packet
  | []=>none
  | p::tail=>if supports p fs then some p else pick fs tail

private theorem witness (fs : List (List Nat)) {p : Packet} (xs : List Packet)
    (h : pick fs xs=some p) : p∈xs ∧ supports p fs=true := by
  induction xs with
  | nil=>simp [pick] at h
  | cons a rest ih=>
    by_cases ok : supports a fs=true
    · have eq : a=p:=by simpa [pick,ok] using h
      subst p
      exact ⟨by simp,ok⟩
    · have tail : pick fs rest=some p:=by simpa [pick,ok] using h
      have r:=ih tail
      exact ⟨List.mem_cons_of_mem _ r.1,r.2⟩

def matching (fs : List (List Nat)) := pick fs catalog.val

theorem found {fs : List (List Nat)} {p : Packet} (hit : matching fs=some p) :
    accepts p=true ∧ supports p fs=true := by
  have w:=witness fs catalog.val hit
  exact ⟨List.all_eq_true.mp catalog.property p w.1,w.2⟩

def indexed := Exact.Certificate.IndexedBlocks.ofCheckedLists accepts sources

def entry (k : Nat) : Packet := if h : k< indexed.val.size then indexed.val.get ⟨k,h⟩ else default

theorem valid (k : Nat) (hk : k< indexed.val.size) : accepts (entry k)=true := by
  unfold entry
  rw [dite_eq_left hk]
  exact indexed.property ⟨k,hk⟩

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll
