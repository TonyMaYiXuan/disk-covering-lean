module

public import DiskCovering.N30.Lower.B18.K10.Triangle
meta import DiskCovering.N30.Lower.B18.K10.Triangle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourTariffs
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle
abbrev Key:=Fin 35
def rowArr : Array (Weights) := #[⟨0,![0,0,0],![0,0,0]⟩,⟨100000,![-50000,0,0],![0,0,0]⟩,⟨100000,![-50000,0,0],![2500,0,0]⟩,⟨100000,![-50000,0,0],![6600,0,0]⟩,⟨100000,![-50000,0,0],![25001,0,0]⟩,⟨100000,![0,0,0],![-6600,0,0]⟩,⟨100000,![0,0,0],![-4200,0,0]⟩,⟨100000,![0,0,0],![-2500,0,25001]⟩,⟨100000,![0,0,0],![-2500,25001,0]⟩,⟨100000,![0,-50000,0],![0,0,0]⟩,⟨100000,![0,-50000,0],![0,2500,0]⟩,⟨100000,![0,-50000,0],![0,6600,0]⟩,⟨100000,![0,-50000,0],![0,25001,0]⟩,⟨100000,![0,0,0],![0,-6600,0]⟩,⟨100000,![0,0,0],![0,-4200,0]⟩,⟨100000,![0,0,0],![0,-2500,25001]⟩,⟨100000,![0,0,-50000],![0,0,0]⟩,⟨100000,![0,0,-50000],![0,0,2500]⟩,⟨100000,![0,0,-50000],![0,0,6600]⟩,⟨100000,![0,0,-50000],![0,0,25001]⟩,⟨100000,![0,0,0],![0,0,-6600]⟩,⟨100000,![0,0,0],![0,0,-4200]⟩,⟨100000,![0,0,0],![0,0,0]⟩,⟨100000,![0,0,0],![0,0,25001]⟩,⟨100000,![0,0,0],![0,4200,25001]⟩,⟨100000,![0,0,0],![0,25001,-2500]⟩,⟨100000,![0,0,0],![0,25001,0]⟩,⟨100000,![0,0,0],![0,25001,4200]⟩,⟨100000,![0,0,0],![4200,0,25001]⟩,⟨100000,![0,0,0],![4200,25001,0]⟩,⟨100000,![0,0,0],![25001,-2500,0]⟩,⟨100000,![0,0,0],![25001,0,-2500]⟩,⟨100000,![0,0,0],![25001,0,0]⟩,⟨100000,![0,0,0],![25001,0,4200]⟩,⟨100000,![0,0,0],![25001,4200,0]⟩]
theorem rowArr_size : rowArr.size = 35 := rfl
def row (i : Key) : Weights := rowArr[i.val]'(by rw [rowArr_size]; exact i.isLt)
def unitsArr : Array (Nat) := #[0,82236,88171,98635,154407,111201,117741,208792,208792,82236,88171,98635,154407,111201,117741,208792,82236,88171,98635,154407,111201,117741,129927,215062,226297,208792,215062,226297,226297,226297,208792,208792,215062,226297,226297]
theorem unitsArr_size : unitsArr.size = 35 := rfl
def units (i : Key) : Nat := unitsArr[i.val]'(by rw [unitsArr_size]; exact i.isLt)
set_option maxRecDepth 200000 in
theorem bank : ∀i:Key,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (row i)≤(units i:ℚ)/100000:=by native_decide
def same (a b : Weights) := decide (a.area=b.area ∧ a.angle=b.angle ∧ a.edge=b.edge)
def find (r : Weights) := (List.finRange 35).find? (fun i=>same r (row i))
def price (r : Weights) : ℚ:=match find r with | some i=>(units i:ℚ)/100000 | none=>DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare r
theorem sound (r : Weights) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare r≤price r:=by
  unfold price
  cases h:find r with
  | none=>exact le_rfl
  | some i=>
    rw [find] at h
    have condition:same r (row i)=true:=List.find?_some (p:=fun j=>same r (row j)) h
    obtain ⟨a,b,c⟩:=of_decide_eq_true condition
    have extw (s t : Weights) (w : s.area=t.area) (u : s.angle=t.angle) (v : s.edge=t.edge) : s=t:=by
      cases s;cases t;congr
    rw [extw r (row i) a b c]
    exact bank i
end DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourTariffs
