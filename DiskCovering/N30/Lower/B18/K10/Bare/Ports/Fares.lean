module

public import DiskCovering.N30.Lower.B18.K10.Triangle
meta import DiskCovering.N30.Lower.B18.K10.Triangle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortFares
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle
abbrev Key:=Fin 22
def rowArr : Array (Weights) := #[⟨100000,![-50000,-50000,-50000],![0,0,0]⟩,⟨100000,![-50000,-50000,0],![0,0,0]⟩,⟨100000,![-50000,-45000,-45000],![0,0,0]⟩,⟨100000,![-50000,-45000,0],![0,0,0]⟩,⟨100000,![-50000,0,-50000],![0,0,0]⟩,⟨100000,![-50000,0,-45000],![0,0,0]⟩,⟨100000,![-50000,0,0],![0,0,0]⟩,⟨100000,![-45000,-50000,-45000],![0,0,0]⟩,⟨100000,![-45000,-50000,0],![0,0,0]⟩,⟨100000,![-45000,-45000,-50000],![0,0,0]⟩,⟨100000,![-45000,-45000,0],![0,0,0]⟩,⟨100000,![-45000,0,-50000],![0,0,0]⟩,⟨100000,![-45000,0,-45000],![0,0,0]⟩,⟨100000,![-45000,0,0],![0,0,0]⟩,⟨100000,![0,-50000,-50000],![0,0,0]⟩,⟨100000,![0,-50000,-45000],![0,0,0]⟩,⟨100000,![0,-50000,0],![0,0,0]⟩,⟨100000,![0,-45000,-50000],![0,0,0]⟩,⟨100000,![0,-45000,-45000],![0,0,0]⟩,⟨100000,![0,-45000,0],![0,0,0]⟩,⟨100000,![0,0,-50000],![0,0,0]⟩,⟨100000,![0,0,-45000],![0,0,0]⟩]
theorem rowArr_size : rowArr.size = 22 := rfl
def row (i : Key) : Weights := rowArr[i.val]'(by rw [rowArr_size]; exact i.isLt)
def unitsArr : Array (Int) := #[-2715297,3026999,-1664648,3502259,3026999,3502259,8223515,-1664648,3502259,-1664648,3973770,3502259,3973770,8659778,3026999,3502259,8223515,3502259,3973770,8659778,8223515,8659778]
theorem unitsArr_size : unitsArr.size = 22 := rfl
def units (i : Key) : Int := unitsArr[i.val]'(by rw [unitsArr_size]; exact i.isLt)
set_option maxRecDepth 200000 in
theorem bank : ∀i:Key,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (row i)≤(units i:ℚ)/10000000:=by native_decide
def same (a b : Weights) := decide (a.area=b.area ∧ a.angle=b.angle ∧ a.edge=b.edge)
def find (r : Weights) := (List.finRange 22).find? (fun i=>same r (row i))
def price (r : Weights) : ℚ:=match find r with | some i=>(units i:ℚ)/10000000 | none=>DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare r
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

end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortFares
