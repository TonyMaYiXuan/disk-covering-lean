module

public import DiskCovering.Certificate.Interval.CosineBoxCertificate
public import DiskCovering.N6.Lower.Path.PathStressData

@[expose] public section

/-! The actual path energy terms and the complete 30-leaf midpoint tree. -/

namespace DiskCovering.N6.Lower.PathAngle
open DiskCovering.Exact.CosineBoxCertificate
open PathStress

def terms (k : Fin 15) : Term :=
  let i := (pairLeft k).val
  let j := (pairRight k).val
  let a : ℚ := ((i : ℚ)-(j : ℚ)) * (59/50)
  ⟨j,i,a,2*pairWeight k,(if i-j=1 ∨ i-j=5 then 0 else -1),a-4/5,a⟩

def target : ℚ := 15457/50000

/-- Postorder with `0` for a leaf and `a` through `o` for lexicographic edges. -/
def code : String := "00j00a00aja00j00jm00m000mojkd000af00ae00e00eai00e00j00jemgl"

end DiskCovering.N6.Lower.PathAngle
