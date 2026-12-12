module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Price
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Price
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge.Price

structure Row where
  span : ℕ
  faces : ℕ
  slope : ℚ
  intercept : ℚ

def Row.cut (r : Row) : DiskCovering.N30.Lower.Classification.ShortCaps.RodPrice :=
  ⟨r.span,r.slope,r.slope*(2*3.141592)-(16-r.span:ℕ)*r.intercept-r.faces*DiskCovering.N30.Lower.Classification.AngleSupport.charge⟩

def rows : Fin 6 → Row :=
  ![⟨1,34,1.316,0.21842⟩,
    ⟨2,33,1.303,0.21333⟩,
    ⟨3,32,1.287,0.20708⟩,
    ⟨4,31,1.321,0.22039⟩,
    ⟨5,30,1.441,0.26811⟩,
    ⟨6,33,2.698,0.79854⟩]

theorem verified (i : Fin 6) :
    1≤(rows i).slope ∧ 0≤(rows i).intercept ∧ (rows i).span=i.val+1 ∧
    35≤(rows i).faces+(rows i).span ∧
    DiskCovering.N30.Lower.Classification.AngleSupport.check (rows i).slope (rows i).intercept 17 0 (1/2)=true ∧
    check (rows i).cut 17 0 2=true := by
  revert i; native_decide

end DiskCovering.N30.Lower.Classification.ThreeEdge.Price
