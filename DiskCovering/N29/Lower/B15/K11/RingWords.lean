module

public import DiskCovering.N29.Lower.B15.K11.RingData
public import DiskCovering.N29.Lower.B15.Bridge.Census
meta import DiskCovering.N29.Lower.B15.K11.RingData
meta import DiskCovering.N29.Lower.B15.Bridge.Census

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
open Geometry.Basic (length)
open Bridge.Classification.FifteenBridgeTrace.RunBook.Census (choices included)
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
abbrev S := Fin 11
abbrev Id := Fin 426

def key (g : S→ℕ) := ∑ j,g j*3^j.val
def address (g : S→ℕ) := rawAddress.getD (key g) (-1)
def gAt (i : Id) (j : S) := (wordKeys.getD i.val 0).toNat / 3^j.val % 3
def price (i : Id) := priceIndex.getD i.val (-2)
def index (n : ℕ) : Id := ⟨(n/22)%426,by omega⟩
def axis (n : ℕ) (j : S) : S := let s := ((n%11:ℕ):S); if n/11%2=0 then s+j else s-j
def hit (g : S→ℕ) : Bool := let a := address g; let n := a.toNat
  decide (0≤a ∧ n<9372 ∧ (price (index n)=(-1) ∨ 0≤price (index n)) ∧ ∀ j,g j=gAt (index n) (axis n j))
def word (l : List ℕ) (j : S) := l[j.val]?.getD 0
def zeroes (g : S→ℕ) := (Finset.univ.filter (fun j => g j=0)).card
def bank := (choices 11 15).all (fun l => if zeroes (word l)≤3 then hit (word l) else true)
set_option maxHeartbeats 0 in
theorem all_shapes : bank=true := by native_decide

theorem table_address (g : S→ℕ) (hg : ∀ j,g j≤2) (total : ∑ j,g j=15) (empty : zeroes g≤3) :
    0≤address g ∧ (address g).toNat<9372 ∧
    (price (index (address g).toNat)=(-1) ∨ 0≤price (index (address g).toNat)) ∧
    ∀ j,g j=gAt (index (address g).toNat) (axis (address g).toNat j) := by
  let l := List.ofFn g
  have same : word l=g := by
    funext j
    have len : l.length=11 := List.length_ofFn
    have lt : j.val<l.length := by simpa only [len] using j.isLt
    rw [word,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  have cap (a) (h : a∈l) : a≤2 := by obtain ⟨j,e⟩ := List.mem_ofFn.mp h;exact e ▸ hg j
  have mem := included l cap
  have yes : l∈choices 11 15 := by simpa only [l,List.length_ofFn,List.sum_ofFn,total] using mem
  have test := List.all_eq_true.mp all_shapes l yes
  have check : hit g=true := by simpa only [same,empty,ite_true] using test
  unfold hit at check
  dsimp only at check
  exact of_decide_eq_true check

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
