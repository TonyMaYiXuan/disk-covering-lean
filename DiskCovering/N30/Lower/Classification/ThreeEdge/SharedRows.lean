module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Price
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Price

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge.Price
open Root (upperRadiusQ)

def boundaryTariff : B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.25,1.83,0⟩

def sharedAt (b k reserve : ℕ) : DiskCovering.N30.Lower.Classification.ShortCaps.RodPrice :=
  let c:=2*upperRadiusQ^2
  ⟨k,c*9.25,c*(9.25*(2*3.141592)-(b-k:ℕ)*1.83-(reserve:ℚ)*1.3)⟩

abbrev shared (k : ℕ) := sharedAt 17 k 17

theorem paid_switch :
    B17Profile.Switch.SeventeenProfile.check (t:=boundaryTariff) 22 true ⟨0,2048,0,2048⟩=true := by
  native_decide

theorem shared_checked (j : Fin 7) : check (shared (j.val+1)) 17 0 2=true := by
  revert j; native_decide

theorem eighteen_checked (j : Fin 8) : check (sharedAt 18 (j.val+1) 15) 17 0 2=true := by
  revert j; native_decide

end DiskCovering.N30.Lower.Classification.ThreeEdge.Price
