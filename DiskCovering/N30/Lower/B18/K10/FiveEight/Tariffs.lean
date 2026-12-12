module

public import DiskCovering.N30.Lower.B18.K10.Triangle
meta import DiskCovering.N30.Lower.B18.K10.Triangle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.FiveEight.B18Actual.TenFiveEightTariffs
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle
abbrev Key:=Fin 45
def rowArr : Array (Weights) := #[⟨100000,![-69000,0,0],![2400,0,0]⟩,⟨100000,![-69000,0,0],![8900,0,0]⟩,⟨100000,![-69000,0,35300],![12000,0,0]⟩,⟨100000,![-69000,35300,0],![12000,0,0]⟩,⟨100000,![-50000,0,0],![-2400,0,0]⟩,⟨100000,![-50000,0,0],![0,0,0]⟩,⟨100000,![-50000,0,0],![8200,0,0]⟩,⟨100000,![-50000,0,0],![11700,0,0]⟩,⟨100000,![0,0,35300],![-12000,0,-8200]⟩,⟨100000,![0,35300,0],![-12000,-8200,0]⟩,⟨100000,![0,0,0],![-8900,0,0]⟩,⟨100000,![0,-69000,0],![0,2400,0]⟩,⟨100000,![0,-69000,0],![0,8900,0]⟩,⟨100000,![0,-69000,35300],![0,12000,0]⟩,⟨100000,![0,-50000,0],![0,-2400,0]⟩,⟨100000,![0,-50000,0],![0,0,0]⟩,⟨100000,![0,-50000,0],![0,8200,0]⟩,⟨100000,![0,-50000,0],![0,11700,0]⟩,⟨100000,![0,0,35300],![0,-12000,-8200]⟩,⟨100000,![0,0,0],![0,-8900,0]⟩,⟨100000,![0,0,-69000],![0,0,2400]⟩,⟨100000,![0,0,-69000],![0,0,8900]⟩,⟨100000,![0,0,-50000],![0,0,-2400]⟩,⟨100000,![0,0,-50000],![0,0,0]⟩,⟨100000,![0,0,-50000],![0,0,8200]⟩,⟨100000,![0,0,-50000],![0,0,11700]⟩,⟨100000,![0,0,0],![0,0,-8900]⟩,⟨100000,![0,0,0],![0,0,4800]⟩,⟨100000,![0,0,0],![0,0,8200]⟩,⟨100000,![0,0,35300],![0,0,-11700]⟩,⟨100000,![0,0,35300],![0,0,-4800]⟩,⟨100000,![0,0,0],![0,4800,0]⟩,⟨100000,![0,0,0],![0,8200,0]⟩,⟨100000,![0,35300,0],![0,-11700,0]⟩,⟨100000,![0,35300,0],![0,-8200,-12000]⟩,⟨100000,![0,35300,0],![0,-4800,0]⟩,⟨100000,![0,35300,-69000],![0,0,12000]⟩,⟨100000,![0,0,0],![4800,0,0]⟩,⟨100000,![0,0,0],![8200,0,0]⟩,⟨100000,![35300,0,0],![-11700,0,0]⟩,⟨100000,![35300,0,0],![-8200,-12000,0]⟩,⟨100000,![35300,0,0],![-8200,0,-12000]⟩,⟨100000,![35300,0,0],![-4800,0,0]⟩,⟨100000,![35300,-69000,0],![0,12000,0]⟩,⟨100000,![35300,0,-69000],![0,0,12000]⟩]
theorem rowArr_size : rowArr.size = 45 := rfl
def row (i : Key) : Weights := rowArr[i.val]'(by rw [rowArr_size]; exact i.isLt)
def unitsArr : Array (Nat) := #[71561,86826,135972,135972,76876,82236,102963,112815,111084,111084,105236,71561,86826,135972,76876,82236,102963,112815,111084,105236,71561,86826,76876,82236,102963,112815,105236,144815,155911,131847,153225,144815,155911,131847,111084,153225,135972,144815,155911,131847,111084,111084,153225,135972,135972]
theorem unitsArr_size : unitsArr.size = 45 := rfl
def units (i : Key) : Nat := unitsArr[i.val]'(by rw [unitsArr_size]; exact i.isLt)
set_option maxRecDepth 200000 in
theorem bank : ∀i:Key,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (row i)≤(units i:ℚ)/100000:=by native_decide
def same (a b : Weights) := decide (a.area=b.area ∧ a.angle=b.angle ∧ a.edge=b.edge)
def find (r : Weights) := (List.finRange 45).find? (fun i=>same r (row i))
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
end DiskCovering.N30.Lower.B18.K10.FiveEight.B18Actual.TenFiveEightTariffs
