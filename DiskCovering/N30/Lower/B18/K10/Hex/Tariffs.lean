module

public import DiskCovering.N30.Lower.B18.K10.Triangle
meta import DiskCovering.N30.Lower.B18.K10.Triangle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle
abbrev Key:=Fin 25
def rowArr : Array (Weights) := #[⟨0,![0,0,0],![0,0,0]⟩,⟨100000,![-50000,0,0],![-2400,0,0]⟩,⟨100000,![-50000,0,0],![1600,0,0]⟩,⟨100000,![-50000,0,0],![14200,0,0]⟩,⟨100000,![-50000,0,0],![43302,0,0]⟩,⟨100000,![0,0,0],![-14800,-14200,-14200]⟩,⟨100000,![0,0,0],![-14200,-14800,-14200]⟩,⟨100000,![0,0,0],![-14200,-14200,-14800]⟩,⟨100000,![0,0,0],![-1600,-1600,43302]⟩,⟨100000,![0,0,0],![-1600,43302,-1600]⟩,⟨100000,![0,-50000,0],![0,-2400,0]⟩,⟨100000,![0,-50000,0],![0,1600,0]⟩,⟨100000,![0,-50000,0],![0,14200,0]⟩,⟨100000,![0,-50000,0],![0,43302,0]⟩,⟨100000,![0,0,-50000],![0,0,-2400]⟩,⟨100000,![0,0,-50000],![0,0,1600]⟩,⟨100000,![0,0,-50000],![0,0,14200]⟩,⟨100000,![0,0,-50000],![0,0,43302]⟩,⟨100000,![0,0,0],![2400,14800,43302]⟩,⟨100000,![0,0,0],![2400,43302,14800]⟩,⟨100000,![0,0,0],![14800,2400,43302]⟩,⟨100000,![0,0,0],![14800,43302,2400]⟩,⟨100000,![0,0,0],![43302,-1600,-1600]⟩,⟨100000,![0,0,0],![43302,2400,14800]⟩,⟨100000,![0,0,0],![43302,14800,2400]⟩]
theorem rowArr_size : rowArr.size = 25 := rfl
def row (i : Key) : Weights := rowArr[i.val]'(by rw [rowArr_size]; exact i.isLt)
def unitsArr : Array (Nat) := #[0,76876,85993,120172,218368,341,341,341,276196,276196,76876,85993,120172,218368,76876,85993,120172,218368,329243,329243,329243,329243,276196,329243,329243]
theorem unitsArr_size : unitsArr.size = 25 := rfl
def units (i : Key) : Nat := unitsArr[i.val]'(by rw [unitsArr_size]; exact i.isLt)
set_option maxRecDepth 200000 in
theorem bank : ∀i:Key,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (row i)≤(units i:ℚ)/100000:=by native_decide
def same (a b : Weights) := decide (a.area=b.area ∧ a.angle=b.angle ∧ a.edge=b.edge)
def find (r : Weights) := (List.finRange 25).find? (fun i=>same r (row i))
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
end DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexTariffs
